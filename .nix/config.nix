## The MetaRocq that CI builds for a CertiRocq PR: the "MetaRocq: <version>"
## line of the PR's description, e.g. "MetaRocq: #1401" (a MetaRocq PR) or
## "MetaRocq: lbox-value-shape" (a branch).  The workflow passes the
## description in PR_BODY; without such a line (pushes to main, local
## nix-shell) it is MetaRocq's 9.1 branch.  Likewise the vo-checker
## (MetaRocq/vo-checker, the theories of bootstrap/voreader): a
## "VoChecker: <version>" line, e.g. "VoChecker: #3", or its main branch.  An edit of the description
## reruns CI (rerunning the jobs would not do: they see the description of
## the event that started them).  MetaRocq does the same for CertiRocq, with
## a link to a CertiRocq PR on the first line of its PRs' descriptions.
let
  prBody = builtins.getEnv "PR_BODY";
  prLines = builtins.filter builtins.isString (builtins.split "\r?\n" prBody);
  versionFor = name: default:
    let
      versionOf = line: builtins.match
        "[[:space:]]*${name}:[[:space:]]*([^[:space:]]+)[[:space:]]*" line;
      versions = builtins.concatMap
        (line: let m = versionOf line; in if m == null then [ ] else m) prLines;
    in if versions == [ ] then default else builtins.head versions;
  metarocqVersion = versionFor "[Mm]eta[Rr]ocq" "9.1";
  vocheckerVersion = versionFor "[Vv]o-?[Cc]hecker" "main";
in
{
  ## DO NOT CHANGE THIS
  format = "1.0.0";
  ## unless you made an automated or manual update
  ## to another supported format.

  ## The attribute to build from the local sources,
  ## either using nixpkgs data or the overlays located in `.nix/rocq-overlays`
  ## and `.nix/coq-overlays`
  ## Will determine the default main-job of the bundles defined below
  attribute = "CertiRocq";

  no-rocq-yet = true;

  ## Maybe the shortname of the library is different from
  ## the name of the nixpkgs attribute, if so, set it here:
  # pname = "{{shortname}}";

  default-bundle = "default";
  ## When generating GitHub Action CI, one workflow file
  ## will be created per bundle
  bundles."default" = { coqPackages = {
      coq.override.version = "9.1";
      compcert.job = false;
      compcert.override.version = "3.17";
      wasmcert.job = false;
      wasmcert.override.version = "v2.2.1";
      ExtLib.job = false;
      ExtLib.override.version = "0.13.0";
      # Equations by its nixpkgs release name: it is then built with the coq
      # shims (coqc), which dune's coq.theory needs (a git tag builds as dev,
      # without them).
      equations.job = false;
      equations.override.version = "1.3.1+9.1";
      # MetaRocq's 9.1 branch, or the version a PR's description asks for (see
      # metarocqVersion above), built with dune by its overlay in
      # .nix/coq-overlays/metarocq (a copy of that branch's).
      metarocq.job = false;
      metarocq.override.version = metarocqVersion;
      # One job per MetaRocq package that CertiRocq uses, which builds (and
      # caches) the packages they depend on.
      metarocq-erasure.job = true;
      metarocq-safechecker.job = true;
      # The theories of the .vo reader, which bootstrap/voreader compiles: the
      # main branch of MetaRocq/vo-checker, or the version a PR's description asks
      # for (see vocheckerVersion above), built by its overlay in
      # .nix/coq-overlays/metarocq-vo-checker (a copy of vo-checker's).
      metarocq-vo-checker.job = true;
      metarocq-vo-checker.override.version = vocheckerVersion;
      # theories/ alone, into dune's shared cache, from which the CertiRocq and
      # CertiRocq-bootstrap jobs start: a PR that does not change theories/ reuses the
      # cached build (see the CertiRocq overlay).
      CertiRocq-theories.job = true;
      # CertiRocq with bootstrap = true, see its overlay.
      CertiRocq-bootstrap.job = true;
    }; rocqPackages = {
      rocq-core.override.version = "9.1";
    };
  };

  bundles."default".push-branches = ["main"];
  ## genNixActions makes the workflow run on pull_request_target, and on
  ## pull_request only for changes to the workflow file.  GitHub no longer
  ## starts the pull_request_target runs (startup_failure).  After regenerating
  ## .github/workflows/nix-action-default.yml, replace its pull_request and
  ## pull_request_target triggers by a plain, unfiltered pull_request one, as
  ## in MetaRocq, so that each PR runs the workflow of its own branch (fork
  ## PRs then cannot push to the cachix caches, but are still built), with
  ## the "edited" type, and add back its top-level env PR_BODY (the PR's
  ## description, which chooses the MetaRocq and vo-checker versions: see
  ## metarocqVersion above).  The metarocq-vo-checker job, and the dependencies of the
  ## CertiRocq and CertiRocq-bootstrap jobs on it and on CertiRocq-theories, are
  ## also added by hand.  So is, until coq-nix-toolbox has it, the step
  ## "Determine which commit to test" of each job: its trial merge with the base
  ## gets a git identity (the runners have none, and git merge needs one even
  ## with --no-commit: without it, the step tested the head of the PR instead of
  ## its merge), and it warns when it tests the head.

  ## Cachix caches to use in CI
  ## Below we list some standard ones
  cachix.coq = { };
  cachix.math-comp = { };
  cachix.coq-community = { };
  cachix.metarocq = {};

  cachix.metarocq.authToken = "CACHIX_AUTH_TOKEN";

}
