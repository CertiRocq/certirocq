#!/usr/bin/env sh

set -eu

FILES=$(cat TESTS)
TMPDIR=$(mktemp -d "${TMPDIR:-/tmp}/certirocq-codegen.XXXXXX")
trap 'rm -rf "$TMPDIR"' EXIT HUP INT TERM
TOTAL=0
PASSED=0

# The C compiler (clang, or else gcc, unless CCOMPILER is set: not CC, which build
# environments set to their default compiler) and the directory of the C
# runtime, which the dune rule sets
CCOMPILER=${CCOMPILER:-$(command -v clang || command -v gcc)}
RUNTIME=${RUNTIME:?RUNTIME must be the directory of the C runtime}

# Prints a command, then runs it
run() {
    echo "$@"
    "$@"
}

for f in $FILES
do
    TOTAL=$((TOTAL + 1))
    expected="./expected_outputs/${f%%_*}.txt"
    actual="${TMPDIR}/${f}.txt"

    # The primitive tests also need the runtime of the primitive types
    case "${f}" in
        prims_*|unboxed_*) PRIMS="${RUNTIME}/prim_int63.c ${RUNTIME}/prim_floats.c ${RUNTIME}/prim_string.c" ;;
        *) PRIMS= ;;
    esac
    # shellcheck disable=SC2086
    if ! run ${CCOMPILER} -o "${f}" -w -Wno-everything -O2 -fno-omit-frame-pointer -I"${RUNTIME}" \
         main.c glue.c "${RUNTIME}/gc_stack.c" "${RUNTIME}/certirocq_gc.c" ${PRIMS} "CertiRocq.Tests.tests.${f}.c" -lm; then
        echo "FAIL ${f}: compilation failed" >&2
        exit 1
    fi

    if [ ! -x "${f}" ]; then
        echo "FAIL ${f}: executable not found" >&2
        exit 1
    fi

    echo "Running ${f}..."
    "./${f}" > "${actual}"

    if cmp -s "${actual}" "${expected}"; then
        PASSED=$((PASSED + 1))
        echo "PASS ${f}"
    else
        echo "FAIL ${f}: output differed from ${expected}" >&2
        echo "Expected output:" >&2
        cat "${expected}" >&2
        echo "Actual output:" >&2
        cat "${actual}" >&2
        exit 1
    fi
done

echo "PASS ${PASSED}/${TOTAL} codegen tests"
