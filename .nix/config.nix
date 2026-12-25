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
  shell-attribute = "CertiRocq-tests";

  ## Maybe the shortname of the library is different from
  ## the name of the nixpkgs attribute, if so, set it here:
  # pname = "{{shortname}}";

  default-bundle = "default";
  ## When generating GitHub Action CI, one workflow file
  ## will be created per bundle
  bundles."default" = { rocqPackages = {
      coq.override.version = "9.1";
      compcert.job = false;
      compcert.override.version = "3.18";
      wasmcert.job = false;
      wasmcert.override.version = "v2.2.2";
      ExtLib.job = false;
      ExtLib.override.version = "0.13.0";
      # Equations by its nixpkgs release name: it is then built with the coq
      # shims (coqc), which dune's coq.theory needs (a git tag builds as dev,
      # without them).
      equations.job = false;
      equations.override.version = "1.3.1+9.1";
      # The split packages use metarocq-unstable, derived from this same override.
      metarocq.job = false;
      metarocq.override.version = metarocqVersion;
      # One job per MetaRocq package that CertiRocq uses, which builds (and
      # caches) the packages they depend on.
      metarocq-erasure.job = true;
      metarocq-erasure.overrideAttrs = _: {
        enableParallelBuilding = false;
      };
      metarocq-safechecker.job = true;
      metarocq-safechecker.overrideAttrs = _: {
        enableParallelBuilding = false;
      };
      vochecker.job = true;
      vochecker.override.version = vocheckerVersion;
      vochecker.overrideAttrs = old: {
        # MarshalWriteCorrect.v is memory-heavy; parallel Rocq compiles can OOM on CI runners.
        enableParallelBuilding = false;
        preBuild = (old.preBuild or "") + ''
          ulimit -s unlimited || true
        '';
        doCheck = true;
        checkPhase = ''
          runHook preCheck
          dune build -p rocq-metarocq-vo-checker @runtest -j 1
          runHook postCheck
        '';
      };
      rocq-core.override.version = "9.1";
    };
  };

  bundles."default".push-branches = ["main"];
  # The workflow is maintained by hand: it tests both the Dune workspace
  # and the split nixpkgs packages, and passes PR_BODY for version selection.

  ## Cachix caches to use in CI
  ## Below we list some standard ones
  cachix.coq = { };
  cachix.math-comp = { };
  cachix.coq-community = { };
  cachix.metarocq = {};

  cachix.metarocq.authToken = "CACHIX_AUTH_TOKEN";

}
