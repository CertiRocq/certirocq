#!/usr/bin/env sh
set -eu
CCOMPILER=${CCOMPILER:-$(command -v clang || command -v gcc)}
# Keep diagnostics enabled and reject metadata left over from generated printers.
compile_glue() {
    "$CCOMPILER" -Werror=int-conversion -Werror=missing-braces -I"$RUNTIME" \
      -c "$1.c" -o "$1.o"
    if grep -E 'names_of_|print_|printf|lparen_lit|unk_lit|tests_erased' "$1.c" "$1.h"; then
        echo 'Unexpected generated printer support or erased type' >&2
        exit 1
    fi
}

for mode in anf anf0 anf1 cps cps0 cps1 cps3; do
    compile_glue "glue_$mode"
    "$CCOMPILER" "-DGLUE_HEADER=\"glue_$mode.h\"" -I"$RUNTIME" main.c "glue_$mode.o" "f_$mode.c" \
      "$RUNTIME/gc_stack.c" "$RUNTIME/certirocq_gc.c" -o "test_$mode"
    "./test_$mode"
done

for mode in anf cps remap_anf remap_cps; do
    remapped=0
    case "$mode" in remap_*) remapped=1 ;; esac
    compile_glue "tree_glue_$mode"
    "$CCOMPILER" "-DGLUE_HEADER=\"tree_glue_$mode.h\"" "-DREMAPPED=$remapped" \
      -I"$RUNTIME" unboxed_main.c "tree_glue_$mode.o" "tree_$mode.c" \
      "$RUNTIME/gc_stack.c" "$RUNTIME/certirocq_gc.c" -o "tree_test_$mode"
    "./tree_test_$mode"
done
