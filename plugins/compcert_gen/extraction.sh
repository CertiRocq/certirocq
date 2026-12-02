#!/bin/sh
# Prints the extraction of the plugin ($1) with CompCert's backend: the Requires and directives
# of $2 before its main Separate Extraction, whose roots are extended by those of $3.
awk -v hdr="$2" -v roots="$3" '
  /^Separate Extraction$/ && !h { while ((getline l < hdr) > 0) print l; h = 1 }
  /^ *Compiler\.pipeline_fo_plugin\.compile_fo_io\.$/ {
    sub(/\.$/, ""); print; while ((getline l < roots) > 0) print l; r = 1; next }
  { print }
  END { if (!h || !r) { print "extraction.sh: anchors not found in " FILENAME > "/dev/stderr"; exit 1 } }
' "$1"
