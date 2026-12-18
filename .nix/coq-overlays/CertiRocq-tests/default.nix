{
  CertiRocq,
  compcert,
  pkgs,
  rocq-core,
  vochecker,
  # The toolbox passes version to the shell attribute as well as CertiRocq.
  ...
}:

CertiRocq.overrideAttrs (old: {
  pname = "CertiRocq-tests";
  name = "CertiRocq-tests-${old.version}";
  buildInputs = (old.buildInputs or [ ]) ++ [ rocq-core.ocamlPackages.cmdliner vochecker ];
  nativeBuildInputs = old.nativeBuildInputs ++ [ pkgs.nodejs_22 pkgs.python3 ];

  # The split nixpkgs build checks all proofs. The workspace tests use local
  # plugins, so build just their dependencies and share one Dune build tree.
  buildPhase = ''
    runHook preBuild
    export ROCQPATH="''${ROCQPATH:+$ROCQPATH:}''${COQPATH-}"
    unset COQPATH
    build() {
      dune build --display=short ''${enableParallelBuilding:+-j $NIX_BUILD_CORES} "$@"
    }
    build @@compiler @runtest
    BENCH_ANNOTATIONS=github RUNS=3 build @bootstrap/certirocqchk/bench-hott \
      || echo "::warning title=certirocqchk benchmark::the benchmark failed"

    # This replaces the default plugin, so run the Asm route last.
    rm -rf submodules/CompCert
    mkdir -p submodules
    cp -r ${compcert.src} submodules/CompCert
    chmod -R u+w submodules/CompCert
    COMPCERT_BACKEND=1 build plugins @tests/fo_io/runtest
    echo "::notice title=COMPCERT_BACKEND=1::CompileIO passed through the Asm route"
    runHook postBuild
  '';
  installPhase = "mkdir -p $out";
})
