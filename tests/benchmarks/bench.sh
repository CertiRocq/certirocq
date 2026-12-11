#!/usr/bin/env bash
# One benchmark run of the compilers and checkers of a build tree (see README.md).
#
#   bench.sh self    TAG WORKLOAD   certirocqc compiling itself: certirocq emit, with the
#                                   options of WORKLOAD in workloads.txt
#   bench.sh check   TAG ARGS...    certirocq check -v --eta ARGS...
#   bench.sh prof    TAG WORKLOAD   as self, recorded with samply
#   bench.sh chkprof TAG ARGS...    as check, recorded with samply
#   bench.sh stress  TAG PROGRAM OPTIONS...
#                                   the definition PROGRAM of stress/Monads.v, compiled by
#                                   certirocq compile --compiler ocaml OPTIONS...: the
#                                   median of the times that RUNS runs (default 5) of the
#                                   executable print, and the binds, closures and functions
#                                   of its IR (certirocq compile show-ir)
#   bench.sh stressprof TAG PROGRAM OPTIONS...
#                                   as stress, with one run recorded with samply
#
# Environment:
#   BUILD  the dune build tree to run (default: the checkout's _build); a copy made with
#          cp -cR works, so that the checkout can be rebuilt during the runs
#   OUT    where the logs (OUT/runs/TAG.log), the profiles (OUT/profiles/TAG.json.gz) and
#          the build directories of the workloads (OUT/work/TAG) go (default: _bench)
#
# The runs use the nix environment of the checkout (.nix/env-exec, through cachix
# watch-exec metarocq when cachix is installed), with its MetaRocq, from a clean
# environment, with the CertiRocq installed in BUILD as the only one on the load paths,
# and a 64 MB stack.
set -e
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
HERE=$ROOT/tests/benchmarks
BUILD=$(cd "${BUILD:-$ROOT/_build}" && pwd)
OUT=${OUT:-$ROOT/_bench}
mkdir -p "$OUT/runs" "$OUT/profiles" "$OUT/work"
OUT=$(cd "$OUT" && pwd)

[ $# -ge 3 ] || { sed -n '2,19p' "$0"; exit 2; }
mode=$1 TAG=$2; shift 2
log=$OUT/runs/$TAG.log

# The tools found from the caller's PATH, before the environment is cleared
nix_dir=$(dirname "$(command -v nix)")
samply=$(command -v samply || true)
cachix=$(command -v cachix || true)
watch=(); [ -n "$cachix" ] && watch=("$cachix" watch-exec metarocq --)

# A build tree with its own MetaRocq (a composed build, metarocq/ in the checkout)
# replaces the MetaRocq of the nix environment
mr_filt=cat
[ -d "$BUILD/install/default/lib/coq/user-contrib/MetaRocq" ] && mr_filt="grep -iv metarocq"

# Runs a command (a bash script) in the nix environment of the checkout, with the load
# paths of BUILD
in_env() {
  /usr/bin/env -i HOME="$HOME" USER="$USER" LC_ALL=C PATH="$nix_dir:/usr/bin:/bin" \
    ${OCAMLRUNPARAM:+OCAMLRUNPARAM=$OCAMLRUNPARAM} \
    "${watch[@]}" "$ROOT/.nix/env-exec" bash -c '
filt() { printf "%s" "$1" | tr ":" "\n" | grep -v "_build/install" | '"$mr_filt"' | paste -sd: -; }
export COQPATH=$(filt "$COQPATH")
export ROCQPATH='"$BUILD"'/install/default/lib/coq/user-contrib:$(filt "$ROCQPATH")
export OCAMLPATH='"$BUILD"'/install/default/lib:$(filt "$OCAMLPATH")
export PATH='"$BUILD"'/install/default/bin:$(filt "$PATH")
ulimit -s 65520
'"$1"
}

field() { grep -o "$1" "$log" | tail -1 | awk "{print \$$2}"; }
peak() { grep 'maximum resident' "$log" | awk '{printf "%.0f MB", $1/1048576}'; }
checked() { grep -o 'Environment is well-formed ([^)]*)\|^[0-9]* of the [0-9]* declarations[^:]*' "$log" | head -1; }

case $mode in
self|prof)
  W=$1; d=$OUT/work/$TAG
  opts=$(awk -v w="$W" '$1 == w { $1 = ""; print }' "$HERE/workloads.txt")
  [ -n "$opts" ] || { echo "$W: no such workload in workloads.txt"; exit 2; }
  rm -rf "$d"; mkdir -p "$d/$W"
  emit="certirocq emit -v --time $opts -d $d/$W CertiRocq.CertiRocqC.Compiler.CertiRocqC certirocqc"
  if [ $mode = self ]; then run="/usr/bin/time -l $emit"
  else run="export CERTIROCQ_LARGE_STACK=1; $samply record --save-only --unstable-presymbolicate -o $OUT/profiles/$TAG.json.gz -- $emit"; fi
  (cd "$d" && in_env "$run") > "$log" 2>&1 || { echo "$TAG: failed, see $log"; exit 1; }
  echo "$TAG: compile $(field 'Time taken [0-9.]*' 3) command $(field 'certirocq: compiled [^ ]* in [0-9.]*' 5)" \
    "$( [ $mode = self ] && echo "real $(grep ' real' "$log" | awk '{print $1}') peak $(peak)")" \
    "md5 $(cat "$d/$W"/*.c "$d/$W"/*.h 2>/dev/null | md5 -q)";;
check|chkprof)
  if [ $mode = check ]; then run="/usr/bin/time -l certirocq check -v --eta $*"
  else run="export CERTIROCQ_LARGE_STACK=1; $samply record --save-only --unstable-presymbolicate -o $OUT/profiles/$TAG.json.gz -- certirocq check -v --eta $*"; fi
  # The checker exits with an error when it rejects declarations (of the Stdlib, a few with
  # --quoting verified): a run fails only when it prints no time
  (cd "$OUT/work" && in_env "$run") > "$log" 2>&1 || true
  grep -q 'Time taken' "$log" || { echo "$TAG: failed, see $log"; exit 1; }
  echo "$TAG: $(checked) checker $(field 'Time taken [0-9.]*' 3)" \
    "$( [ $mode = check ] && echo "real $(grep ' real' "$log" | awk '{print $1}') peak $(peak)")";;
stress|stressprof)
  P=$1; shift; d=$OUT/work/$TAG
  rm -rf "$d"; mkdir -p "$d"; cp "$HERE/stress/Monads.v" "$d/"
  opts="--compiler ocaml $*"
  (cd "$d" && in_env "certirocq compile $opts -o $P Monads.v $P && \
    certirocq compile show-ir $opts -o $P Monads.v $P && \
    $( [ $mode = stress ] && echo "for i in \$(seq ${RUNS:-5}); do ./$P; done" ||
       echo "$samply record --save-only --unstable-presymbolicate -o $OUT/profiles/$TAG.json.gz -- ./$P")") > "$log" 2>&1 ||
    { echo "$TAG: failed, see $log"; exit 1; }
  ir=$d/$P.ir
  echo "$TAG: $P median $(grep '^Time taken' "$log" | awk '{print $3}' | sort -n | awk '{a[NR]=$1} END {print a[int((NR+1)/2)]}') s" \
    "binds $(grep -o '\b\(bind\|ret\)\(\$spec[0-9]*\)\?[A-Za-z_]*_[0-9]*(' "$ir" | wc -l | tr -d ' ')" \
    "closures $(grep -c '_clo_[0-9]* := ' "$ir")" \
    "functions $(grep -c '^  fun ' "$ir")";;
*) sed -n '2,19p' "$0"; exit 2;;
esac
