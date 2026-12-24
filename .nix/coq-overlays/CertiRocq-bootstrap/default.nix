{ CertiRocq, compcert, lib, pkgs, rocq-core }:

# Plain nix-build exposes the split CLI with the load paths and compilers
# it needs outside nix-shell. The workspace tests build their own CLI.
CertiRocq.cli.overrideAttrs (old: {
  nativeBuildInputs = old.nativeBuildInputs ++ [ pkgs.makeWrapper ];
  postInstall = (old.postInstall or "") + ''
    export ROCQPATH="''${ROCQPATH:+$ROCQPATH:}''${COQPATH-}"
    wrapProgram $out/bin/certirocq \
      --set OCAMLPATH "$OCAMLFIND_DESTDIR''${OCAMLPATH:+:$OCAMLPATH}" \
      --set ROCQPATH "$ROCQPATH" \
      --unset COQPATH --unset ROCQLIB --unset COQLIB --unset OCAMLFIND_CONF \
      --prefix PATH : ${lib.makeBinPath [
        pkgs.clang compcert rocq-core.ocamlPackages.findlib rocq-core.ocamlPackages.ocaml pkgs.stdenv.cc
      ]} \
      --prefix NIX_CFLAGS_COMPILE_${pkgs.clang.suffixSalt} " " "-isystem ${lib.getDev pkgs.gmp}/include" \
      --prefix NIX_LDFLAGS_${pkgs.clang.suffixSalt} " " "-L${lib.getLib pkgs.gmp}/lib"
  '';
  doInstallCheck = true;
  installCheckPhase = ''
    runHook preInstallCheck
    certirocq() {
      ( set -x; env -i PATH=${lib.makeBinPath [ pkgs.coreutils ]} HOME="$TMPDIR" TMPDIR="$TMPDIR" \
          $out/bin/certirocq "$@" )
    }
    expected=$PWD/tests/cli/expected
    mkdir "$TMPDIR/smoke"
    cp tests/cli/Programs.v "$TMPDIR/smoke/"
    pushd "$TMPDIR/smoke"
    certirocq eval Programs.v demo1 > eval_demo1.txt
    diff -u "$expected/eval_source_demo1.txt" eval_demo1.txt
    for c in unverified-remap ocaml vanilla-ocaml; do
      certirocq eval --compiler $c Programs.v demo1 | diff -u eval_demo1.txt -
    done
    certirocq eval Programs.v demo2 > eval_demo2.txt
    certirocq eval --verified Programs.v demo2 | diff -u eval_demo2.txt -
    certirocq compile -o list_sum Programs.v list_sum
    ./list_sum
    certirocq compile --target wasm -o list_sum.wasm Programs.v list_sum
    [ "$(head -c 4 list_sum.wasm | od -An -c | tr -d " ")" = "\0asm" ]
    popd
    runHook postInstallCheck
  '';
})
