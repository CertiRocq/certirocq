#!/usr/bin/env sh
set -eu
CCOMPILER=${CCOMPILER:-$(command -v clang || command -v gcc)}
for mode in anf anf0 anf1 cps cps0 cps1 cps3; do
    # Compile glue with default diagnostics: pointer/integer conversion errors
    # must not be hidden by the flags used for the compiler's program output.
    "$CCOMPILER" -Werror=int-conversion -I"$RUNTIME" -c "glue_$mode.c" -o "glue_$mode.o"
    if grep -E 'print_|printf|lparen_lit|unk_lit' "glue_$mode.c" "glue_$mode.h"; then
        echo 'Unexpected generated printer support' >&2
        exit 1
    fi
    "$CCOMPILER" "-DGLUE_HEADER=\"glue_$mode.h\"" -I"$RUNTIME" main.c "glue_$mode.o" "f_$mode.c" \
      "$RUNTIME/gc_stack.c" "$RUNTIME/certirocq_gc.c" -o "test_$mode"
    "./test_$mode"
done

for mode in anf cps remap_anf remap_cps; do
    remapped=0
    case "$mode" in remap_*) remapped=1 ;; esac
    "$CCOMPILER" -Werror=int-conversion -I"$RUNTIME" -c "tree_glue_$mode.c" -o "tree_glue_$mode.o"
    "$CCOMPILER" "-DGLUE_HEADER=\"tree_glue_$mode.h\"" "-DREMAPPED=$remapped" \
      -I"$RUNTIME" unboxed_main.c "tree_glue_$mode.o" "tree_$mode.c" \
      "$RUNTIME/gc_stack.c" "$RUNTIME/certirocq_gc.c" -o "tree_test_$mode"
    "./tree_test_$mode"
done
