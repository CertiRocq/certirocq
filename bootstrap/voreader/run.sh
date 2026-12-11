#!/bin/sh
# Builds the .vo reader (voreader.v) with the bootstrapped CertiRocq compiler, and
# compares, on the .vo files given as arguments, its output (for each segment, the
# number of objects, a digest of the heap and the segments whose schema it is valid for,
# and hashes of the decoded opaque proofs and library) with that of the parser and the
# validator of Rocq (checker/analyze.ml and validate.ml, in
# the git checkout $ROCQ_SRC, default ../rocq, at the revision $ROCQ_REV, default V9.1.1,
# the version whose .vo files the reader reads), and of its kernel (ref/refterms.ml).
# It then compares the translation to MetaRocq of the libraries $METAROCQ_LIBS with
# MetaRocq's quotation of them (see below).
#
# This checkout must be built, without its proofs (dune build @bootstrap/voreader/deps): the
# reader is compiled with its theories, its plugins and its runtime, rather than with
# those of the environment (build_voreader.sh).
set -e
cd "$(dirname "$0")"
ROOT=$(cd ../.. && pwd)
ROCQ_SRC=${ROCQ_SRC:-$ROOT/../rocq}
ROCQ_REV=${ROCQ_REV:-V9.1.1}
mkdir -p build
./build_voreader.sh
# The reference, with the parser and the validator of Rocq
rocq_file() { git -C "$ROCQ_SRC" show "$ROCQ_REV:checker/$1"; }
rocq_file analyze.ml | sed -e 's/NewProfile.profile "analyze"/(fun f () -> f ())/' \
  -e 's/NewProfile.profile "instantiate" (fun () -> instantiate pmem) ()/instantiate pmem/' \
  > build/analyze.ml
rocq_file values.ml > build/values.ml
rocq_file values.mli > build/values.mli
rocq_file validate.ml \
  | sed -e 's/NewProfile.profile "validate" (fun () -> val_gen v mem mt_ec o) ()/val_gen v mem mt_ec o/' \
  > build/validate.ml
cp ref/refdigest.ml build/
(cd build && ocamlfind ocamlopt -package unix analyze.ml values.mli values.ml validate.ml \
   refdigest.ml -o refdigest)
# The reference of the decoded values, built against the kernel of Rocq $ROCQ_REV (whose
# OCaml libraries cannot be those of this switch): $REF_ENV is a script that sets PATH and
# OCAMLPATH for the ocamlfind that has them. Without it, the decoded values are not compared.
if [ -n "$REF_ENV" ]; then
  mkdir -p build/refterms
  cp ref/refterms.ml build/refterms/
  (. "$REF_ENV" && cd build/refterms && ocamlfind ocamlopt -package rocq-runtime.kernel \
     -linkpkg refterms.ml -o refterms)
  reference() { build/refdigest "$1"; build/refterms/refterms "$1"; }
  filter() { grep -v '^Time taken'; }
else
  echo "REF_ENV is not set: the decoded values are not compared"
  reference() { build/refdigest "$1"; }
  filter() { grep -v '^Time taken' | grep -v '^opaques terms:' | grep -v '^library: [0-9a-f]*$'; }
fi
# The decoding of terms recurses on their depth (up to 33000 in the corpus).
ulimit -s 65520 2>/dev/null || ulimit -s hard
ok=0; fail=0
for vo in "$@"; do
  if [ "$(build/voreader "$vo" | filter)" = "$(reference "$vo")" ]; then
    ok=$((ok + 1))
  else
    fail=$((fail + 1)); echo "MISMATCH: $vo"
  fi
done
echo "voreader: $ok files agree with Rocq's parser, $fail do not"

# The translation to MetaRocq (bootstrap/voreader/theories/Library.v), compared with MetaRocq's
# quotation (ref/quoteref.sh), on the libraries $METAROCQ_LIBS (logical names; none if
# empty): each is translated in the environment of its dependencies, read before it.
# Their declarations must agree, but for the names of binders, which Rocq may take
# from Arguments rather than from the kernel's terms: such differences are reported.
METAROCQ_LIBS=${METAROCQ_LIBS-Corelib.Init.Logic Corelib.Init.Specif Corelib.Classes.CMorphisms}
mkdir -p build/quoteref
# The .vo file of the library $1
vofile() {
  printf 'Locate Library %s.\n' "$1" > build/quoteref/locate.v
  rocq c build/quoteref/locate.v 2>/dev/null | tr '\n' ' ' | grep -o '[^ ]*\.vo' | head -1
}
# The .vo files of the library $1 and of its dependencies, dependencies first
deps() {
  : > build/quoteref/files; todo=$1; pairs=
  while [ -n "$todo" ]; do
    set -- $todo; l=$1; shift; todo="$*"
    grep -q "^$l " build/quoteref/files && continue
    f=$(vofile "$l")
    [ -n "$f" ] || { echo "MISSING: $l" >&2; continue; }
    echo "$l $f" >> build/quoteref/files
    pairs="$pairs $l $l"
    for d in $(build/voreader -d "$f" | grep -v '^Time taken'); do
      pairs="$pairs $d $l"; todo="$todo $d"
    done
  done
  echo $pairs | tr ' ' '\n' | paste - - | tsort \
    | while read -r l; do awk -v l="$l" '$1 == l { print $2 }' build/quoteref/files; done
}
mok=0; mfail=0
for lib in $METAROCQ_LIBS; do
  r=build/quoteref/$lib
  ref/quoteref.sh "$lib" build/quoteref | LC_ALL=C sort > "$r.ref"
  build/voreader -t $(deps "$lib") | grep -v '^Time taken' | LC_ALL=C sort > "$r.out"
  # name, hash, hash without the instances of inductives, hash without binder names
  LC_ALL=C join -j 1 "$r.ref" "$r.out" > "$r.join"
  LC_ALL=C join -v 1 -j 1 "$r.ref" "$r.out" | awk '{ print "  not translated:", $1 }' > "$r.diff"
  LC_ALL=C join -v 2 -j 1 "$r.ref" "$r.out" | awk '{ print "  not quoted:", $1 }' >> "$r.diff"
  awk '$4 != $7 { print "  differs:", $1 }' "$r.join" >> "$r.diff"
  awk '$2 != $5 && $4 == $7 { print "  differs in the names of binders:", $1 }' "$r.join"
  if [ -s "$r.diff" ]; then
    mfail=$((mfail + 1)); echo "MISMATCH: $lib"; head -20 "$r.diff"
  else
    mok=$((mok + 1))
  fi
done
echo "voreader: $mok libraries agree with MetaRocq's quotation, $mfail do not"
[ "$fail" -eq 0 ] && [ "$mfail" -eq 0 ]
