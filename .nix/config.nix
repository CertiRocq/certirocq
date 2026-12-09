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
      # MetaRocq's lbox-value-shape branch (MetaRocq/metarocq#1401, on 9.1),
      # built with dune by its overlay in .nix/coq-overlays/metarocq (a copy
      # of that branch's). Back to "9.1" once #1401 is merged.
      metarocq.job = false;
      metarocq.override.version = "lbox-value-shape";
      # One job per MetaRocq package that CertiRocq uses, which builds (and
      # caches) the packages they depend on.
      metarocq-erasure.job = true;
      metarocq-safechecker.job = true;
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
  ## PRs then cannot push to the cachix caches, but are still built).

  ## Cachix caches to use in CI
  ## Below we list some standard ones
  cachix.coq = { };
  cachix.math-comp = { };
  cachix.coq-community = { };
  cachix.metarocq = {};

  cachix.metarocq.authToken = "CACHIX_AUTH_TOKEN";

}
