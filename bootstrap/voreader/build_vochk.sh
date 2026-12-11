#!/bin/sh
# Builds vochk (see vochk.v and vochk_main.c) in build/vochk, after the reader
# (build_voreader.sh). The binary holds the units of each mode of vochk, which
# [--mode M] chooses:
# - verified (the default): vochk.v;
# - fast: vochk.v compiled where vochk_fast.v is imported, with nat, positive, N and Z
#   represented by primitive integers (remap_nat.v, remap_int.v) and the small universe
#   levels unboxed, which is not verified.
# Each mode has two units, the checker (BASE.checker) and the input (BASE.input),
# compiled separately to C by the certirocq command (the bootstrapped CertiRocq
# compiler), which imports voreader.v for its primitives, and their symbols
# are prefixed with their names (vochk_fast_checker_body, ...). The checker of a mode is
# compiled again only when it is older than vochk.v, Check.vo (of vo-checker), the
# compiler or the files of its mode (not when MetaRocq changes: remove build/*.checker.c
# then); the input, which
# holds the reader, always.
#
# This checkout must be built: dune build @bootstrap/voreader/deps (see dune).
set -e
cd "$(dirname "$0")"
./build_voreader.sh
. ./build_common.sh

for f in vochk vochk_fast; do rocq_c $f.v; done

# mode BASE OPTIONS: the units of vochk.v compiled with the OPTIONS of the command to
# build/BASE.checker.c and build/BASE.input.c. The glue that applies the closure of the
# checker (build/vochk_glue.c), generated with the checker of the mode vochk, is the
# same for every mode.
mode() {
  local base=$1 glue= u; shift
  [ "$base" = vochk ] && glue="--glue vochk_glue"
  # shellcheck disable=SC2086
  if newer_than "build/$base.checker.c" programs/vochk.v "$VOCHECKER/Check.vo" programs/vochk_fast.v programs/remap_int.v programs/remap_nat.v $COMPILER \
     || { [ -n "$glue" ] && [ ! -f build/vochk_glue.c ]; }; then
    emit -ri voreader $glue "$@" -o "$base.checker" programs/vochk.vo checker
  fi
  emit -ri voreader "$@" -o "$base.input" programs/vochk.vo input
  for u in checker input; do
    prefixed "build/$base.$u.c" "build/$base.$u.o" "${base}_${u}_"
  done
}
mode vochk
# --allow-unverified-remappings enables the remapping of the inductive types to constants
mode vochk_fast --allow-unverified-remappings -ri vochk_fast

# The generated glue stores function pointers in values, without casts
$CC $CFLAGS -w -Wno-int-conversion -Wno-incompatible-pointer-types -c build/vochk_glue.c -o build/vochk_glue.o
$CC $CFLAGS -c runtime/vochk_main.c -o build/vochk_main.o
# shellcheck disable=SC2086
$CC -o build/vochk build/vochk_main.o \
  build/vochk.checker.o build/vochk.input.o \
  build/vochk_fast.checker.o build/vochk_fast.input.o \
  build/vochk_glue.o build/remap_int.o build/voreader_ffi.o $RUNTIME_OBJS -lpthread
