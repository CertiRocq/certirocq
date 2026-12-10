#!/usr/bin/env bash
# The benchmark suite of the compilers and checkers (see README.md):
#
#   suite.sh LABEL
#
# - copies the build tree (cp -cR _build OUT/build-LABEL), unless BUILD is given, so that
#   the checkout can be rebuilt meanwhile;
# - ROUNDS rounds (default 3) of: certirocqc compiling itself (the workloads of SELF) and
#   the checkers on Stdlib.ZArith.BinInt (the --bootstrap variants of CHECKS), on its
#   closure and, with --quoting verified, on all its dependencies;
# - samply profiles (unless PROFILE=0) of the remap compiler compiling itself at -O 2 and
#   of the remap checker, with their categories;
# - the medians, with summarize.py.
# Everything goes to OUT (default: _bench), named LABEL-...
set -e
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
HERE=$ROOT/tests/benchmarks
[ $# = 1 ] || { sed -n '2,16p' "$0"; exit 2; }
LABEL=$1
export OUT=${OUT:-$ROOT/_bench}
ROUNDS=${ROUNDS:-3}
SELF=${SELF:-ext_O1 ext_O1_anf ext_O2 boot_O1 boot_O2 remap_O2}
CHECKS=${CHECKS:-verified unverified-remap}
mkdir -p "$OUT/runs" "$OUT/csv"
if [ -z "$BUILD" ]; then
  export BUILD=$OUT/build-$LABEL
  rm -rf "$BUILD"; cp -cR "$ROOT/_build" "$BUILD"
fi
B=$HERE/bench.sh
info=$OUT/runs/$LABEL-info.txt
{ echo "label $LABEL"; echo "commit $(git -C "$ROOT" rev-parse --short HEAD)$(git -C "$ROOT" diff --quiet HEAD || echo ' (with local changes)')"
  echo "build $BUILD"; echo "start $(date '+%F %T') load $(sysctl -n vm.loadavg)"; } > "$info"
cat "$info"

for i in $(seq "$ROUNDS"); do
  for w in $SELF; do $B self "$LABEL-$w-$i" "$w"; done
  for b in $CHECKS; do
    $B check "$LABEL-chk-$b-$i" --bootstrap "$b" Stdlib.ZArith.BinInt
    $B check "$LABEL-chkall-$b-$i" --bootstrap "$b" --quoting verified Stdlib.ZArith.BinInt
  done
done
echo "end of the runs $(date '+%F %T') load $(sysctl -n vm.loadavg)" | tee -a "$info"

if [ "${PROFILE:-1}" = 1 ]; then
  P=$OUT/profiles; C=$BUILD/default/bootstrap
  $B prof "$LABEL-prof-remap_O2" remap_O2
  $B chkprof "$LABEL-chkprof-remap" --bootstrap unverified-remap Stdlib.ZArith.BinInt
  $B chkprof "$LABEL-chkprof-remap-all" --bootstrap unverified-remap --quoting verified Stdlib.ZArith.BinInt
  {
    python3 "$HERE/profile.py" "$P/$LABEL-prof-remap_O2.json.gz" "$C"/certirocqc/remap/*.c \
      --categories compiler --csv c "certirocqc (remap) compiling itself at -O 2"
    python3 "$HERE/profile.py" "$P/$LABEL-chkprof-remap-all.json.gz" "$C"/certirocqchk/remap/*.c "$C"/voreader/plugin/*.c \
      --categories checker --csv k "certirocqchk (remap) on Stdlib.ZArith.BinInt and all its dependencies" | tail -n +2
    python3 "$HERE/profile.py" "$P/$LABEL-chkprof-remap.json.gz" "$C"/certirocqchk/remap/*.c \
      --categories checker --csv kc "certirocqchk (remap) on the closure of Stdlib.ZArith.BinInt" | tail -n +2
  } > "$OUT/csv/$LABEL-remap_profile.csv"
  echo "== $OUT/csv/$LABEL-remap_profile.csv"; cat "$OUT/csv/$LABEL-remap_profile.csv"
fi
python3 "$HERE/summarize.py" "$OUT" "$LABEL"
echo "done $(date '+%F %T')" | tee -a "$info"
