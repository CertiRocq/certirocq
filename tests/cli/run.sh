#!/usr/bin/env sh
# The tests of the certirocq command, on small programs of the benchmarks
# (Programs.v) and on benchmarks of tests/lib (Benchmarks.v), loaded compiled (a .vo,
# or a module of the load path) or interpreted (source/Programs.v, without a .vo):
#
# - the values that `certirocq eval` prints, against expected/eval_NAME.txt, and
#   those that `certirocq eval --verified` reads back with the verified readback
#   (Verified.v);
# - the output of `certirocq check`, against expected/check_NAME.txt;
# - the executables that `certirocq compile` builds, in several variants
#   (optimization levels, CPS, CompCert, --verified), which must run;
# - the WebAssembly modules of `--target wasm`, the same with both bootstrapped compilers;
# - the options that it refuses.
#
# The compiler is the bootstrapped one of the verified pipeline by default; the other
# bootstrapped one and the extracted ones (--compiler) give the same results.
#
# The dune rule sets CERTIROCQ, the command, and FLAGS, the -Q options mapping the
# theories of the plugins, which the command passes to Rocq. With UPDATE=1, the
# script writes the expected outputs instead of comparing with them. The tests of
# CompCert, and of eval --verified, are skipped when ccomp is not in the PATH.

set -eu

CERTIROCQ=${CERTIROCQ:-certirocq}
FLAGS=${FLAGS:?FLAGS must give the -Q options of the theories of the plugins}
UPDATE=${UPDATE:-0}
TMP=$(mktemp -d "${TMPDIR:-/tmp}/certirocq-cli.XXXXXX")
trap 'rm -rf "$TMP"' EXIT HUP INT TERM
TOTAL=0
PASSED=0
FAILED=""

pass() {
    PASSED=$((PASSED + 1))
    echo "PASS $1"
}

# Reports the failure of the test $1, with what the command printed ($2: its
# output, $3: its errors)
fail() {
    FAILED="${FAILED} $1"
    echo "FAIL $1" >&2
    for f in "$2" "$3"; do
        if [ -s "$f" ]; then head -c 4000 "$f" >&2; fi
    done
}

# certirocq COMMAND ARGS...: the command, with FLAGS, output $TMP/$name.out and
# errors $TMP/$name.err
certirocq() {
    subcommand=$1
    shift
    # shellcheck disable=SC2086 # FLAGS is a list of options
    "$CERTIROCQ" "$subcommand" $FLAGS "$@" >"$TMP/$name.out" 2>"$TMP/$name.err"
}

# expect_output NAME EXPECTED ARGS...: certirocq ARGS... succeeds and prints
# expected/EXPECTED.txt (which UPDATE=1 writes, unless the test is named otherwise:
# it then compares with the output of the test EXPECTED)
expect_output() {
    name=$1
    reference=$2
    expected="expected/$reference.txt"
    shift 2
    TOTAL=$((TOTAL + 1))
    cmd=$1
    shift
    if ! certirocq "$cmd" "$@"; then
        fail "$name: certirocq $cmd failed" "$TMP/$name.out" "$TMP/$name.err"
    elif [ "$UPDATE" = 1 ] && [ "$name" = "$reference" ]; then
        cp "$TMP/$name.out" "$expected"
        pass "$name (wrote $expected)"
    elif cmp -s "$TMP/$name.out" "$expected"; then
        pass "$name"
    else
        echo "Expected:" >"$TMP/$name.diff"
        cat "$expected" >>"$TMP/$name.diff"
        echo "Actual:" >>"$TMP/$name.diff"
        cat "$TMP/$name.out" >>"$TMP/$name.diff"
        fail "$name: the output differs from $expected" "$TMP/$name.diff" "$TMP/$name.err"
    fi
}

# expect_message NAME MESSAGE ARGS...: certirocq ARGS... succeeds, and its output or
# its errors contain MESSAGE
expect_message() {
    name=$1
    message=$2
    shift 2
    TOTAL=$((TOTAL + 1))
    if ! certirocq "$@"; then
        fail "$name: certirocq $1 failed" "$TMP/$name.out" "$TMP/$name.err"
    elif ! grep -q -F -e "$message" "$TMP/$name.out" "$TMP/$name.err"; then
        fail "$name: the output does not say \"$message\"" "$TMP/$name.out" "$TMP/$name.err"
    else
        pass "$name"
    fi
}

# expect_program NAME LIB DEF ARGS...: certirocq compile ARGS... LIB DEF (LIB alone
# when DEF is empty) builds an executable, which runs and exits with code 0
expect_program() {
    name=$1
    lib=$2
    def=$3
    shift 3
    TOTAL=$((TOTAL + 1))
    exe="$TMP/$name"
    if ! certirocq compile "$@" -o "$exe" "$lib" ${def:+"$def"}; then
        fail "$name: certirocq compile failed" "$TMP/$name.out" "$TMP/$name.err"
    elif ! "$exe" >"$TMP/$name.run" 2>&1; then
        fail "$name: the program failed" "$TMP/$name.run" /dev/null
    else
        pass "$name"
    fi
}

# expect_error NAME MESSAGE ARGS...: certirocq ARGS... fails, and its errors
# contain MESSAGE
expect_error() {
    name=$1
    message=$2
    shift 2
    TOTAL=$((TOTAL + 1))
    if certirocq "$@"; then
        fail "$name: certirocq $1 succeeded" "$TMP/$name.out" "$TMP/$name.err"
    elif ! grep -q -F -e "$message" "$TMP/$name.out" "$TMP/$name.err"; then
        fail "$name: the error does not say \"$message\"" "$TMP/$name.out" "$TMP/$name.err"
    else
        pass "$name"
    fi
}

# Evaluation

for d in demo1 demo2 list_sum clos rec_clos rec_clos2; do
    expect_output "eval_$d" "eval_$d" eval Programs.vo "$d"
done
for d in vs_easy binom color; do
    expect_output "eval_$d" "eval_$d" eval CertiRocq.Tests.cli.Benchmarks "$d"
done
# Interpreted, the value is printed with the notations of the file
expect_output eval_source_demo1 eval_source_demo1 eval source/Programs.v demo1

# The values of first-order inductive types (Verified.v), which the verified readback of
# eval --verified reads back too (below), except for the unboxed constructors of v_wrap
# and v_boxed, which the unverified readback reads as blocks
for d in v_color v_z v_tree v_shape v_flags; do
    expect_output "eval_$d" "eval_verified_$d" eval Verified.vo "$d"
done
# A primitive array literal
expect_output eval_v_array eval_v_array eval Verified.vo v_array

# eval --verified: the verified pipeline, with CompCert, which compiles the runtime too
if command -v ccomp >/dev/null 2>&1; then
    expect_output eval_compcert eval_list_sum eval --cc compcert Programs.vo list_sum
    # The verified pipeline gives the same value, which the verified readback does not
    # read: lists have a parameter of type Type
    expect_output eval_verified_demo2 eval_demo2 eval --verified Programs.vo demo2
    expect_message eval_verified_fallback "read back without proof" \
        eval --verified Programs.vo demo2
    # The verified readback reads back the values of first-order inductive types
    for d in v_color v_z v_wrap v_tree v_shape v_boxed v_flags; do
        expect_output "eval_verified_$d" "eval_verified_$d" eval --verified Verified.vo "$d"
    done
    expect_message eval_verified_readback "Verified readback executed" \
        eval -v --verified --time Verified.vo v_shape
    # The verified pipeline builds array literals, which the verified readback does not
    # read back
    expect_output eval_verified_v_array eval_v_array eval --verified Verified.vo v_array
else
    echo "SKIP the tests of eval --verified: ccomp is not in the PATH"
fi

# Checking

expect_output check_Programs check_Programs check Programs.vo
expect_output check_source_Programs check_source_Programs check source/Programs.v
# The declarations checked (--scope): only those of the library, the others trusted,
# as Rocq when it compiles it; all those of its dependencies only with --quoting verified
expect_output check_library_Programs check_Programs check --scope library Programs.vo
expect_error check_all_metarocq "needs the verified quotation" check --scope all Programs.vo
# The flags of the checker: Flags.v needs --eta and --type-in-type, and fails with
# --indices-matter or --no-prop-sub-type (without --type-in-type, which does not check
# the universes at all). The check of the environment goes on after a declaration that
# does not typecheck, and reports all of them: without the flags, eta_fun and
# type_in_set.
expect_error check_Flags "while checking CertiRocq.Tests.cli.Flags.eta_fun" check Flags.vo
expect_error check_Flags_all_errors "while checking CertiRocq.Tests.cli.Flags.type_in_set" check Flags.vo
expect_error check_Flags_count "2 of the" check Flags.vo
expect_output check_Flags_flags check_Flags_flags check --eta --type-in-type Flags.vo
expect_output check_Flags_no_check_univs check_Flags_flags check --eta --no-check-univs Flags.vo
expect_error check_Flags_indices_matter "CertiRocq.Tests.cli.Flags.index_type" check --eta --indices-matter Flags.vo
expect_error check_Flags_prop_sub_type "while checking CertiRocq.Tests.cli.Flags.prop_type" check --eta --no-prop-sub-type Flags.vo

# Compilation

# The definition main, by default
expect_program compile_main Programs.vo ""
expect_program compile_O0 Programs.vo demo2 -O 0
expect_program compile_cps Programs.vo rec_clos --cps
expect_program compile_binom CertiRocq.Tests.cli.Benchmarks binom
expect_program compile_source source/Programs.v list_sum

if command -v ccomp >/dev/null 2>&1; then
    expect_program compile_compcert Programs.vo list_sum --cc compcert
    expect_program compile_verified Programs.vo demo1 --verified
else
    echo "SKIP the tests of CompCert: ccomp is not in the PATH"
fi

# The unverified-remap variant of the compiler and of the checker, whose numbers are
# integers of arbitrary size, gives the same results, and the same C code

# expect_same_emit NAME LIB DEF: certirocq emit writes the same C code for DEF with
# both variants
expect_same_emit() {
    name=$1
    TOTAL=$((TOTAL + 1))
    mkdir -p "$TMP/$name.verified" "$TMP/$name.remap"
    if ! certirocq emit --compiler verified -d "$TMP/$name.verified" "$2" "$3"; then
        fail "$name: certirocq emit failed" "$TMP/$name.out" "$TMP/$name.err"
    elif ! certirocq emit --compiler unverified-remap -d "$TMP/$name.remap" "$2" "$3"; then
        fail "$name: certirocq emit --compiler unverified-remap failed" "$TMP/$name.out" "$TMP/$name.err"
    elif ! diff -r "$TMP/$name.verified" "$TMP/$name.remap" >"$TMP/$name.diff" 2>&1; then
        fail "$name: the C code differs" "$TMP/$name.diff" /dev/null
    else
        pass "$name"
    fi
}

expect_output eval_remap_demo1 eval_demo1 eval --compiler unverified-remap Programs.vo demo1
for d in binom color; do
    expect_output "eval_remap_$d" "eval_$d" eval --compiler unverified-remap CertiRocq.Tests.cli.Benchmarks "$d"
done
expect_program compile_remap_binom CertiRocq.Tests.cli.Benchmarks binom --compiler unverified-remap
expect_same_emit emit_remap_binom CertiRocq.Tests.cli.Benchmarks binom
expect_same_emit emit_remap_color CertiRocq.Tests.cli.Benchmarks color
expect_output check_remap_Programs check_Programs check --checker unverified-remap Programs.vo
expect_output check_remap_Flags_flags check_Flags_flags \
    check --checker unverified-remap --eta --type-in-type Flags.vo
expect_error check_remap_Flags_indices_matter "CertiRocq.Tests.cli.Flags.index_type" \
    check --checker unverified-remap --eta --indices-matter Flags.vo

# The extracted compilers, CertiRocq.Plugin (which the command loads) and the vanilla
# plugin (which it links), give the same results as the default
for c in ocaml vanilla-ocaml; do
    expect_output "eval_${c}_demo1" eval_demo1 eval --compiler "$c" Programs.vo demo1
    expect_output "eval_${c}_binom" eval_binom eval --compiler "$c" CertiRocq.Tests.cli.Benchmarks binom
    expect_program "compile_${c}_binom" CertiRocq.Tests.cli.Benchmarks binom --compiler "$c"
done
if command -v ccomp >/dev/null 2>&1; then
    expect_output eval_verified_ocaml_v_shape eval_verified_v_shape \
        eval --compiler ocaml --verified Verified.vo v_shape
fi

# WebAssembly (--target wasm), with the bootstrapped compilers and the extracted one of
# CertiRocq.Plugin, whose modules tests/wasm runs

# expect_same_wasm NAME LIB DEF: certirocq emit --target wasm writes the same module for
# DEF with the two bootstrapped compilers. The one of CertiRocq.Plugin numbers the names
# differently, as in C: its session registers the primitives of GMP.
expect_same_wasm() {
    name=$1
    TOTAL=$((TOTAL + 1))
    for c in verified unverified-remap; do
        mkdir -p "$TMP/$name.$c"
        if ! certirocq emit --target wasm --compiler "$c" -d "$TMP/$name.$c" "$2" "$3"; then
            fail "$name: certirocq emit --target wasm --compiler $c failed" "$TMP/$name.out" "$TMP/$name.err"
            return
        fi
    done
    if ! diff -r "$TMP/$name.verified" "$TMP/$name.unverified-remap" >"$TMP/$name.diff" 2>&1; then
        fail "$name: the modules differ" "$TMP/$name.diff" /dev/null
    else
        pass "$name"
    fi
}

# expect_wasm NAME LIB DEF ARGS...: certirocq compile --target wasm ARGS... writes a
# WebAssembly module (which starts with the bytes \0asm)
expect_wasm() {
    name=$1
    lib=$2
    def=$3
    shift 3
    TOTAL=$((TOTAL + 1))
    module="$TMP/$name.wasm"
    if ! certirocq compile --target wasm "$@" -o "$module" "$lib" "$def"; then
        fail "$name: certirocq compile --target wasm failed" "$TMP/$name.out" "$TMP/$name.err"
    elif [ "$(head -c 4 "$module" | od -An -c | tr -d ' ')" != '\0asm' ]; then
        fail "$name: $module is not a WebAssembly module" /dev/null /dev/null
    else
        pass "$name"
    fi
}

expect_same_wasm emit_wasm_demo1 Programs.vo demo1
expect_same_wasm emit_wasm_binom CertiRocq.Tests.cli.Benchmarks binom
expect_wasm compile_wasm_list_sum Programs.vo list_sum
expect_wasm compile_wasm_ocaml_list_sum Programs.vo list_sum --compiler ocaml

# The options of the compiler, from its table of options (-O first, then --lbox-opt and
# --anf-opt in order)
expect_output eval_options_demo1 eval_demo1 \
    eval -O 3 --lbox-opt nocse --anf-opt nospec --anf-opt noapply --time-anf Programs.vo demo1

# Errors

expect_error lbox_opt_unknown "--lbox-opt" eval --lbox-opt nonsense Programs.vo demo1

expect_error verified_cps "the CPS translation (--cps) is not verified" \
    compile --verified --cps Programs.vo demo1
expect_error verified_clang "--verified compiles the C code with CompCert" \
    compile --verified --cc clang Programs.vo demo1
expect_error eval_verified_clang "--verified compiles the C code with CompCert" \
    eval --verified --cc clang Programs.vo demo1
expect_error eval_unknown "not_a_definition" eval Programs.vo not_a_definition
expect_error wasm_vanilla "no backend to WebAssembly" \
    compile --target wasm --compiler vanilla-ocaml Programs.vo demo1
expect_error wasm_glue "--glue: the glue code is C code" \
    emit --target wasm --glue glue Programs.vo demo1
expect_error wasm_cc "--cc: a WebAssembly module is not compiled by a C compiler" \
    compile --target wasm --cc clang Programs.vo demo1
expect_error load_unknown "Unable to locate library" eval CertiRocq.Tests.cli.NoSuchModule demo1

if [ -n "$FAILED" ]; then
    echo "FAIL $((TOTAL - PASSED))/$TOTAL tests of certirocq:$FAILED" >&2
    exit 1
fi
echo "PASS $PASSED/$TOTAL tests of certirocq"
