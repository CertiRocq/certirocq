#!/usr/bin/env sh
# The tests of the verified quoter, on programs of the tests of the certirocq command
# (tests/cli): with --quoting verified, the command evaluates them to the same values
# (tests/cli/expected), and emits the same C code as with MetaRocq's quotation.
#
# The dune rule sets CERTIROCQ, the command, FLAGS, the -Q options of the theories of
# the plugins and of the tests, and CLI, the directory of the tests of the command.
set -eu
CERTIROCQ=${CERTIROCQ:-certirocq}
FLAGS=${FLAGS:?FLAGS must give the -Q options of the theories}
CLI=${CLI:?CLI must be the directory of the tests of the command}
TMP=$(mktemp -d "${TMPDIR:-/tmp}/voreader-plugin.XXXXXX")
trap 'rm -rf "$TMP"' EXIT HUP INT TERM
FAILED=0

check() {
    if [ "$2" = ok ]; then echo "PASS $1"; else echo "FAIL $1" >&2; FAILED=1; fi
}

# eval_ok LIB DEF: the value of DEF, with the verified quotation, is the expected one
eval_ok() {
    # shellcheck disable=SC2086 # FLAGS is a list of options
    if "$CERTIROCQ" eval --quoting verified $FLAGS "$1" "$2" > "$TMP/$2.out" 2> "$TMP/$2.err" \
        && cmp -s "$TMP/$2.out" "$CLI/expected/eval_$2.txt"; then
        check "eval $2" ok
    else
        check "eval $2" failed; cat "$TMP/$2.out" "$TMP/$2.err" >&2
    fi
}

eval_ok "$CLI/Programs.vo" demo1
eval_ok "$CLI/Programs.vo" list_sum
eval_ok CertiRocq.Tests.cli.Benchmarks binom
# A universe polymorphic definition, to which the reader gives an instance
eval_ok "$CLI/Programs.vo" poly_demo

# The check of the declarations of a library alone, the others trusted, in the
# environment of the library and of all its dependencies
# shellcheck disable=SC2086
if "$CERTIROCQ" check --quoting verified --scope library $FLAGS "$CLI/Programs.vo" > "$TMP/check.out" 2> "$TMP/check.err" \
    && cmp -s "$TMP/check.out" "$CLI/expected/check_Programs.txt"; then
    check "check --scope library" ok
else
    check "check --scope library" failed; cat "$TMP/check.out" "$TMP/check.err" >&2
fi

# The file written back by the verified writer of .vo files: compared in memory, then
# written to a file and compared with cmp
# shellcheck disable=SC2086
if "$CERTIROCQ" check vo --rewrite $FLAGS "$CLI/Programs.vo" > "$TMP/rewrite.out" 2> "$TMP/rewrite.err"; then
    check "check vo --rewrite" ok
else
    check "check vo --rewrite" failed; cat "$TMP/rewrite.out" "$TMP/rewrite.err" >&2
fi
# shellcheck disable=SC2086
if "$CERTIROCQ" check vo --rewrite -o "$TMP/Programs.vo" $FLAGS "$CLI/Programs.vo" > "$TMP/rewrite-o.out" 2> "$TMP/rewrite-o.err" \
    && cmp "$CLI/Programs.vo" "$TMP/Programs.vo"; then
    check "check vo --rewrite -o" ok
else
    check "check vo --rewrite -o" failed; cat "$TMP/rewrite-o.out" "$TMP/rewrite-o.err" >&2
fi

# The same C code with both quotations
for d in demo2 poly_demo; do
    for q in metarocq verified; do
        mkdir -p "$TMP/$q"
        # shellcheck disable=SC2086
        "$CERTIROCQ" emit --quoting "$q" $FLAGS -d "$TMP/$q" "$CLI/Programs.vo" "$d" > /dev/null 2> "$TMP/emit.$q.err" \
            || cat "$TMP/emit.$q.err" >&2
    done
    if cmp -s "$TMP/metarocq/CertiRocq.Tests.cli.Programs.$d.c" "$TMP/verified/CertiRocq.Tests.cli.Programs.$d.c"; then
        check "emit $d" ok
    else
        check "emit $d" failed
    fi
done
exit $FAILED
