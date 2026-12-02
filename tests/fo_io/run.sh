#!/usr/bin/env sh
# Feeds inputs/<test>.txt to ./<test> and compares stdout with expected_outputs/<test>.txt.

set -eu

FILES=$(cat TESTS)
TMPDIR=$(mktemp -d "${TMPDIR:-/tmp}/certirocq-fo-io.XXXXXX")
trap 'rm -rf "$TMPDIR"' EXIT HUP INT TERM
TOTAL=0
PASSED=0

for f in $FILES
do
    TOTAL=$((TOTAL + 1))
    expected="./expected_outputs/${f}.txt"
    actual="${TMPDIR}/${f}.txt"

    if [ ! -x "${f}" ]; then
        echo "FAIL ${f}: executable not found" >&2
        exit 1
    fi

    echo "Running ${f}..."
    "./${f}" < "./inputs/${f}.txt" > "${actual}"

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

# Malformed inputs: no output, exit status 1
for case in "negb:maybe" "mirror:(Node Leaf" "srev:(String x61" "vmirror:(VNode VLeaf T)" \
    "lrev:(cons O)" "lrev:(cons true nil)" "swap:(pair (S O))" "last_opt:" "rflip:(Rose true nil nil)" \
    "pt_step:(Build_pt O)" "two:(S" "dup:true" "bpair:(vcons true O vnil)" "evens:(cons true nil)" \
    "bsum:(cons (exist) nil)" "vrec_list:(mk_vrec O)" "psum5:(PNode (exist O))" "pmk:(exist O)"
do
    f=${case%%:*}
    input=${case#*:}
    TOTAL=$((TOTAL + 1))
    status=0
    out=$(printf '%s\n' "${input}" | "./${f}") || status=$?
    if [ "${status}" -eq 1 ] && [ -z "${out}" ]; then
        PASSED=$((PASSED + 1))
        echo "PASS ${f} rejects '${input}'"
    else
        echo "FAIL ${f} on malformed '${input}': status ${status}, output '${out}'" >&2
        exit 1
    fi
done

# Inputs violating an index or a proof field: accepted (with a CompileIO warning)
for case in "v2l:(vcons true (S O) vnil):(cons false nil)" "sig_in:(exist (S O)):(S O)" \
    "bsum:(cons (exist (S (S (S (S (S (S O))))))) nil):(S (S (S (S (S (S O))))))" \
    "vrec_list:(mk_vrec O (vcons true O vnil)):(cons false nil)"
do
    f=${case%%:*}
    rest=${case#*:}
    input=${rest%%:*}
    expected=${rest#*:}
    TOTAL=$((TOTAL + 1))
    out=$(printf '%s\n' "${input}" | "./${f}")
    if [ "${out}" = "${expected}" ]; then
        PASSED=$((PASSED + 1))
        echo "PASS ${f} accepts ill-typed '${input}' (uncovered)"
    else
        echo "FAIL ${f} on ill-typed '${input}': output '${out}', expected '${expected}'" >&2
        exit 1
    fi
done

# The CompileIO warnings of tests.v (compile.log written by the dune rule), each on one line
if [ -f compile.log ]; then
    TOTAL=$((TOTAL + 1))
    if grep '^CompileIO: ' compile.log | grep -v '^CompileIO: wrote ' | cmp -s - expected_warnings.txt; then
        PASSED=$((PASSED + 1))
        echo "PASS CompileIO warnings"
    else
        echo "FAIL CompileIO warnings differ from expected_warnings.txt:" >&2
        grep '^CompileIO: ' compile.log | grep -v '^CompileIO: wrote ' | diff expected_warnings.txt - >&2
        exit 1
    fi
fi

echo "PASS ${PASSED}/${TOTAL} fo_io tests"
