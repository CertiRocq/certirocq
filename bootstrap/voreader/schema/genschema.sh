#!/bin/sh
# Regenerates bootstrap/voreader/theories/Schemas.v from checker/values.ml of the Rocq sources
# in $ROCQ_SRC (default ../../../../rocq), at the git revision $ROCQ_REV (default V9.1.1,
# whose .vo files the reader reads).
set -e
cd "$(dirname "$0")"
ROOT=$(cd ../../.. && pwd)
ROCQ_SRC=${ROCQ_SRC:-$ROOT/../rocq}
ROCQ_REV=${ROCQ_REV:-V9.1.1}
mkdir -p build
for f in values.ml values.mli; do
  git -C "$ROCQ_SRC" show "$ROCQ_REV:checker/$f" > "build/$f"
done
cp genschema.ml build/
(cd build && ocamlfind ocamlc values.mli values.ml genschema.ml -o genschema)
build/genschema > "$ROOT/bootstrap/voreader/theories/Schemas.v"
