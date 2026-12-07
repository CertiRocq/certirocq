#!/usr/bin/env sh
# Compiles the test programs that Plugin.v (with and without the typed erasure)
# and Vanilla.v compiled to C, and runs them: each prints the names of its
# checks that fail. Fails if one does.

set -eu

# The C compiler (clang, or else gcc, unless CCOMPILER is set: not CC, which
# build environments set to their default compiler) and the directory of the
# C runtime, which the dune rule sets
CCOMPILER=${CCOMPILER:-$(command -v clang || command -v gcc)}
RUNTIME=${RUNTIME:?RUNTIME must be the directory of the C runtime}

PROGRAMS="uint63 sint63 float string issues gc"
# The programs that only the CertiRocq plugin compiles
PLUGIN_PROGRAMS="arrays"

# Prints a command, then runs it
run() {
    echo "$@"
    "$@"
}

FAILED=0
for plugin in plugin vanilla typed
do
    programs=${PROGRAMS}
    if [ "${plugin}" = plugin ]; then programs="${programs} ${PLUGIN_PROGRAMS}"; fi
    for p in ${programs}
    do
        exe="${p}_${plugin}"
        run "${CCOMPILER}" -o "${exe}" -w -O2 -I"${RUNTIME}" main.c \
            "CertiRocq.Tests.Primitives.Programs.${exe}.c" \
            "${RUNTIME}/gc_stack.c" "${RUNTIME}/certirocq_gc.c" \
            "${RUNTIME}/prim_int63.c" "${RUNTIME}/prim_floats.c" \
            "${RUNTIME}/prim_string.c" "${RUNTIME}/prim_array.c" -lm
        "./${exe}" || FAILED=1
    done
done
exit ${FAILED}
