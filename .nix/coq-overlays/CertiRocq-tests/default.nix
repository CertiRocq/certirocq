{
  CertiRocq,
  compcert,
  lib,
  mkRocqDerivation,
  pkgs,
  rocq-core,
  vochecker,
  # The toolbox passes version to the shell attribute as well as CertiRocq.
  ...
}:

let
  # CompCert's v3.18 tag still says 3.17 in VERSION. Apply the same
  # corrections as the installed compiler for the backend's version check.
  compcertSource = pkgs.applyPatches {
    inherit (compcert) src patches;
  };

  # Only theory sources and Dune package metadata affect this CI cache.
  theories = CertiRocq.overrideAttrs (old: {
    name = "CertiRocq-theories-${old.version}";
    src = builtins.path {
      name = "source";
      path = old.src;
      filter = path: _: let rel = lib.removePrefix "${old.src}/" path; in
        rel == "theories" || lib.hasPrefix "theories/" rel || rel == "dune-project"
        || (lib.hasSuffix ".opam" rel && !lib.hasInfix "/" rel);
    };
    buildPhase = ''
      export DUNE_CACHE=enabled DUNE_CACHE_STORAGE_MODE=copy DUNE_CACHE_ROOT=$out/dune-cache
      dune build -p rocq-certirocq @theories/all -j "$NIX_BUILD_CORES"
    '';
    installPhase = "rm -rf $out/dune-cache/temp";
  });

  # Override the builder so the core inside the split dependency graph and
  # the workspace tests both start with a writable copy of the same cache.
  cached = CertiRocq.override {
    mkRocqDerivation = args: mkRocqDerivation (args // lib.optionalAttrs (args.pname == "CertiRocq") {
      preBuild = ''
        export DUNE_CACHE=enabled DUNE_CACHE_STORAGE_MODE=copy DUNE_CACHE_ROOT="$TMPDIR/dune-cache"
        cp -r --no-preserve=mode,ownership ${theories}/dune-cache "$DUNE_CACHE_ROOT"
      '';
    });
  };
in
cached.overrideAttrs (old: {
  passthru = old.passthru // { inherit theories; };
  pname = "CertiRocq-tests";
  name = "CertiRocq-tests-${old.version}";
  buildInputs = (old.buildInputs or [ ]) ++ [ rocq-core.ocamlPackages.cmdliner vochecker ];
  nativeBuildInputs = old.nativeBuildInputs ++ [ pkgs.nodejs_22 pkgs.python3 ];

  # Match the release profile used by dune build -p in the theories job.
  buildPhase = ''
    runHook preBuild
    export ROCQPATH="''${ROCQPATH:+$ROCQPATH:}''${COQPATH-}"
    unset COQPATH
    build() {
      dune build --profile release --display=short ''${enableParallelBuilding:+-j $NIX_BUILD_CORES} "$@"
    }
    build @@compiler @runtest
    BENCH_ANNOTATIONS=github RUNS=3 build @bootstrap/certirocqchk/bench-hott \
      || echo "::warning title=certirocqchk benchmark::the benchmark failed"

    # This replaces the default plugin, so run the Asm route last.
    rm -rf submodules/CompCert
    mkdir -p submodules
    cp -r ${compcertSource} submodules/CompCert
    chmod -R u+w submodules/CompCert
    COMPCERT_BACKEND=1 build plugins @tests/fo_io/runtest
    echo "::notice title=COMPCERT_BACKEND=1::CompileIO passed through the Asm route"
    runHook postBuild
  '';
  installPhase = "mkdir -p $out";
})
