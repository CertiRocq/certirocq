#!/bin/sh
# Builds the reader (voreader.v) in build/voreader, with the certirocq command (the
# bootstrapped CertiRocq compiler), and the runtime and the primitives that it and vochk
# use. The binary holds the reader compiled in each mode, which [--mode M] chooses (see
# voreader_main.c):
# - verified (the default): voreader.main, compiled to build/voreader.main.c;
# - fast: voreader.main compiled to build/voreader_fast.main.c where remap_nat.v is
#   imported: nat, positive, N and Z are represented by primitive integers (remap_nat.v,
#   remap_int.v), which is not verified.
# A reader is compiled again when it is older than the theories of the reader, the
# compiler or the files of its mode.
#
# This checkout must be built: dune build @bootstrap/voreader/deps (see dune).
set -e
cd "$(dirname "$0")"
. ./build_common.sh

for f in gc_stack certirocq_gc prim_int63 prim_floats prim_string; do
  if newer_than "build/$f.o" "$RUNTIME/$f.c" "$RUNTIME/$f.h"; then
    $CC $CFLAGS -c "$RUNTIME/$f.c" -o "build/$f.o"
  fi
done
$CC $CFLAGS -c runtime/voreader_ffi.c -o build/voreader_ffi.o
$CC $CFLAGS -c runtime/remap_int.c -o build/remap_int.o
$CC $CFLAGS -c runtime/voreader_main.c -o build/voreader_main.o

for f in asthash voreader remap_int remap_nat; do rocq_c $f.v; done
THEORIES=$(find "$B/bootstrap/voreader/theories" -name '*.vo')

# reader NAME PREFIX OPTIONS: the reader voreader.main compiled to build/NAME.main.c,
# with the OPTIONS of the command, when it is older than its sources, then to
# build/NAME.main.o with its symbols prefixed by PREFIX
reader() {
  local c=build/$1.main.c obj=build/$1.main.o name=$1 prefix=$2; shift 2
  # shellcheck disable=SC2086
  if newer_than "$c" programs/voreader.v programs/remap_int.v programs/remap_nat.v $THEORIES $COMPILER; then
    emit "$@" -o "$name.main" programs/voreader.vo main
  fi
  prefixed "$c" "$obj" "$prefix"
}
reader voreader voreader_
# --allow-unverified-remappings enables the remapping of the inductive types to constants
reader voreader_fast voreader_fast_ --allow-unverified-remappings -ri remap_nat

# shellcheck disable=SC2086
$CC -o build/voreader build/voreader_main.o build/voreader.main.o build/voreader_fast.main.o \
  build/remap_int.o build/voreader_ffi.o $RUNTIME_OBJS -lpthread
