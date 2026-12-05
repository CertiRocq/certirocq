#!/bin/sh
# Prints the extraction of the plugin ($1) with CompCert's backend for the architecture $5 (x86 or
# aarch64): the Requires and directives of $2 and of $3 (those of the architecture) before its
# main Separate Extraction, whose roots are extended by those of $4, where ARCH stands for $5.
set -e
hdr=$(mktemp)
roots=$(mktemp)
trap 'rm -f "$hdr" "$roots"' EXIT
cat "$2" "$3" > "$hdr"
sed "s/compcert\.ARCH\./compcert.$5./g" "$4" > "$roots"
awk -v hdr="$hdr" -v roots="$roots" '
  /^Separate Extraction$/ && !h { while ((getline l < hdr) > 0) print l; h = 1 }
  /^ *Compiler\.pipeline_fo_plugin\.compile_fo_io\.$/ {
    sub(/\.$/, ""); print; while ((getline l < roots) > 0) print l; r = 1; next }
  { print }
  END { if (!h || !r) { print "extraction.sh: anchors not found in " FILENAME > "/dev/stderr"; exit 1 } }
' "$1"
