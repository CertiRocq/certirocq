#!/bin/sh
# Builds the reader (voreader.v) in build/voreader, with the bootstrapped CertiRocq
# compiler, and the runtime and the primitives that it and vochk use. The binary holds
# the reader compiled in each mode, which [--mode M] chooses (see voreader_main.c):
# - verified (the default): driver.v, compiled to build/voreader.main.c;
# - fast: driver_fast.v, with nat, positive, N and Z represented by primitive integers
#   (remap_nat.v, remap_int.v), which is not verified.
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

# reader DRIVER C PREFIX FILES: the reader compiled by DRIVER.v to build/C.main.c, then
# to build/C.main.o with its symbols prefixed by PREFIX, when it is older than FILES
reader() {
  local drv=$1 c=build/$2.main.c obj=build/$2.main.o prefix=$3; shift 3
  # shellcheck disable=SC2086
  if newer_than "$c" "programs/$drv.v" programs/voreader.v "$@" $THEORIES $COMPILER; then rocq_c "$drv.v"; fi
  prefixed "$c" "$obj" "$prefix"
}
reader driver voreader voreader_
reader driver_fast driver_fast voreader_fast_ programs/remap_int.v programs/remap_nat.v

# shellcheck disable=SC2086
$CC -o build/voreader build/voreader_main.o build/voreader.main.o build/driver_fast.main.o \
  build/remap_int.o build/voreader_ffi.o $RUNTIME_OBJS -lpthread
