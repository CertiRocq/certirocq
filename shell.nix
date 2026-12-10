# Development shell for CertiRocq.
#
# `nix-shell` picks this file over default.nix.  It gives the dependencies of
# CertiRocq in the default bundle of the coq-nix-toolbox (see default.nix and
# .nix/config.nix): Rocq 9.1, Stdlib, Equations, ExtLib, CompCert, WasmCert
# and the MetaRocq packages of its 9.1 branch (see .nix/coq-overlays), built
# with OCaml 5 (with flambda and frame pointers) rather than the OCaml 4.14
# that nixpkgs uses for Rocq 9.1.  It also has what is needed to work on
# CertiRocq from VS Code and with agents:
#
#  - the VsRocq language server (`vsrocqtop`) of nixpkgs, for Rocq 9.1;
#  - pyrocq (`pyrocq-server`), the Rocq document manager used by rocq-mcp
#    (>= 0.4.0), which needs OCaml >= 5.3;
#  - the OCaml language server (`ocamllsp`), for the plugins;
#  - clang, GMP, Node.js and Python, for the C and Wasm tests;
#  - samply, the sampling profiler (`samply record CMD`).
#
# Nothing of it is in the binary caches: the first nix-shell builds OCaml,
# Rocq, the libraries and MetaRocq (a few hours).  CertiRocq itself is built
# in the shell with dune; its plugins must be built with the OCaml of the
# shell that loads them (vsrocqtop, pyrocq-server).
#
# VS Code can run `vsrocqtop` in this environment through .nix/vsrocqtop,
# by setting "vsrocq.path": ".nix/vsrocqtop" in .vscode/settings.json.
# More generally, `.nix/env-exec cmd args` runs any command in it, e.g. the
# OCaml language server for the OCaml Platform extension, with
# "ocaml.sandbox": { "kind": "custom",
#   "template": "<this checkout>/.nix/env-exec $prog $args" }.
#
# `nix-shell --arg ocaml5 false` gives instead the shell of the toolbox, with
# OCaml 4.14 as in CI, and `nix-shell --argstr job <job>` the environment of
# that CI job, e.g. `--argstr job CertiRocq`.
#
# Only nix-shell uses this file: CI (nix-build) still goes through default.nix.
args@{ ocaml5 ? true, ... }:
let
  toolboxArgs = builtins.removeAttrs args [ "ocaml5" ];

  # With a job, the toolbox gives the list of its derivations, a single one.
  shells = import ./default.nix ({ inNixShell = true; } // toolboxArgs);
  toolboxShell =
    let shell = if builtins.isList shells then builtins.head shells else shells;
        rocqPackages = shell.passthru.pkgs.rocqPackages;
    in shell.overrideAttrs (o: {
      nativeBuildInputs = (o.nativeBuildInputs or [ ]) ++ [
        rocqPackages.vsrocq-language-server
        shell.passthru.pkgs.samply
      ];
      passthru = (o.passthru or { }) // {
        inherit (rocqPackages) vsrocq-language-server coq-lsp;
      };
    });

  # The packages of the toolbox for the bundle, with Rocq built with the
  # latest OCaml of nixpkgs.  nixpkgs hardcodes OCaml 4.14 for Rocq 9.0-9.1
  # in rocq-core and in the coq compatibility package, which selects its
  # OCaml on its own: both are overridden.  The libraries (coqPackages is an
  # alias of rocqPackages) are then built with that OCaml.
  setup = (import ./default.nix ({ inNixShell = false; }
    // builtins.removeAttrs toolboxArgs [ "job" ])).passthru.setup;
  bundle = toolboxArgs.bundle or setup.config.default-bundle;
  pkgs = setup.instances.${bundle}.pkgs.appendOverlays [
    (self: super:
      let
        ocamlPackages = self.ocaml-ng.ocamlPackages_latest.overrideScope
          (oself: osuper: {
            ocaml = osuper.ocaml.override {
              flambdaSupport = true;
              framePointerSupport = true;
            };
            # pyrocq needs memprof-limits, whose nixpkgs version (0.2.1)
            # does not support OCaml 5.
            memprof-limits = osuper.memprof-limits.overrideAttrs (o: {
              version = "0.3.0";
              src = self.fetchFromGitLab {
                owner = "gadmm";
                repo = "memprof-limits";
                tag = "v0.3.0";
                hash = "sha256-k/uB1jDQtE/PkVPU8zg8cpOmlPttTWVpKerQ0HuWfuI=";
              };
              nativeBuildInputs = (o.nativeBuildInputs or [ ])
                ++ [ oself.cppo ];
              meta = o.meta // { broken = false; };
            });
          });
      in {
        rocqPackages = super.rocqPackages.overrideScope (rself: rsuper: {
          rocq-core = rsuper.rocq-core.override {
            customOCamlPackages = ocamlPackages;
          };
          coq = rsuper.coq.override { customOCamlPackages = ocamlPackages; };
          # CompCert's configure only accepts OCaml 4.05 to 4.14, without
          # this flag (as in nixpkgs for its dev version).  Its
          # configurePhase ends with a line continuation and a newline.
          compcert = rsuper.compcert.overrideAttrs (o: {
            configurePhase = o.configurePhase + "  -ignore-ocaml-version\n";
          });
        });
      })
  ];
  rocqPackages = pkgs.rocqPackages;
  ocamlPackages = rocqPackages.rocq-core.ocamlPackages;

  pyrocq = ocamlPackages.buildDunePackage {
    pname = "pyrocq";
    version = "0.1.0";
    src = pkgs.fetchFromGitHub {
      owner = "LLM4Rocq";
      repo = "pyrocq";
      tag = "0.1.0";
      sha256 = "0m8xvc169lk4ikjgd6jghsls1r40sqfr2rbsynr8xiqx7bnddvl8";
    };
    nativeBuildInputs = [ ocamlPackages.atdgen pkgs.makeWrapper ];
    buildInputs = [ rocqPackages.rocq-core ]
      ++ (with ocamlPackages; [
        findlib
        yojson
        atdgen-runtime
        memprof-limits
      ]);
    doCheck = false;
    # pyrocq-server links Rocq as a library, which looks for the prelude
    # relative to findlib's directory, not where rocq-core installs it.
    postInstall = ''
      wrapProgram $out/bin/pyrocq-server \
        --set-default ROCQLIB ${rocqPackages.rocq-core}/lib/coq
    '';
  };

  # The dependencies of the CertiRocq derivation (.nix/coq-overlays/CertiRocq),
  # to keep in sync with it, and the development tools.
  ocaml5Shell = pkgs.mkShell {
    name = "certirocq-ocaml${ocamlPackages.ocaml.version}";
    nativeBuildInputs = [
      rocqPackages.rocq-core
      ocamlPackages.ocaml
      ocamlPackages.findlib
      ocamlPackages.dune_3
      rocqPackages.vsrocq-language-server
      pyrocq
      ocamlPackages.ocaml-lsp
      # The plugin compiles the C code it generates, and the tests run it
      pkgs.clang
      # For the Wasm tests
      pkgs.nodejs_22
      pkgs.python3
      # The sampling profiler (`samply record CMD`): its call stacks need the
      # frame pointers that the generated C is compiled with
      pkgs.samply
    ];
    buildInputs = [
      rocqPackages.rocq-core
      rocqPackages.coq
      rocqPackages.stdlib
      rocqPackages.equations
      rocqPackages.ExtLib
      rocqPackages.compcert
      rocqPackages.wasmcert
      rocqPackages.metarocq-erasure
      rocqPackages.metarocq-safechecker
      ocamlPackages.zarith
      ocamlPackages.stdlib-shims
      # The command line of the certirocq command (bootstrap/certirocq)
      ocamlPackages.cmdliner
      pkgs.gmp
    ];
    # The build of this checkout, once `dune build @install` has run: its
    # programs, and the CertiRocq libraries and plugins for Rocq and findlib
    # (e.g. for `From CertiRocq Require ...` in a file outside theories/)
    shellHook = ''
      _certirocq_install=${toString ./.}/_build/install/default
      export PATH="$_certirocq_install/bin''${PATH:+:$PATH}"
      export OCAMLPATH="$_certirocq_install/lib''${OCAMLPATH:+:$OCAMLPATH}"
      export ROCQPATH="$_certirocq_install/lib/coq/user-contrib''${ROCQPATH:+:$ROCQPATH}''${COQPATH:+:$COQPATH}"
      # Rocq warns about COQPATH, deprecated, which the setup hooks of the Rocq packages
      # set along with ROCQPATH: its directories are in ROCQPATH now
      unset COQPATH
      unset _certirocq_install
    '';
    passthru = {
      inherit pkgs pyrocq;
      inherit (rocqPackages) vsrocq-language-server;
    };
  };
in
if ocaml5 && !(args ? job) then ocaml5Shell else toolboxShell
