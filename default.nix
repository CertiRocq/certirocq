{ config ? {}, withEmacs ? false, print-env ? false, do-nothing ? false,
  update-nixpkgs ? false, ci-matrix ? false,
  override ? {}, coq-override ? {}, ocaml-override ? {}, global-override ? {},
  bundle ? null, job ? null, inNixShell ? null, src ? ./.,
}@args:
let auto = fetchGit {
  url = "https://github.com/coq-community/coq-nix-toolbox.git";
  ref = "master";
  rev = import .nix/coq-nix-toolbox.nix;
};
  # A plain `nix-build` builds the CertiRocq-bootstrap job, which installs the
  # certirocq command as ./result/bin/certirocq, rather than the CertiRocq package
  # alone. Only nix-build leaves inNixShell unset: nix-shell sets it, and shell.nix
  # too, which uses the toolbox's default derivation. The CI, which names its job,
  # and the toolbox's other uses are unchanged.
  plainBuild = job == null && inNixShell == null && !print-env && !do-nothing
    && !update-nixpkgs && !ci-matrix;
in
import auto ({inherit src;} // args
  // (if plainBuild then { job = "CertiRocq-bootstrap"; } else {}))
