#!/bin/sh
# Updates the lists of extracted modules in plugins/*/dune and plugins/compcert_gen/compcert.inc
# (for the architecture of the installed coq-compcert), which dune needs to know in advance, when the extracted code changes (e.g. with a new
# dependency of the compiler).
# The extractions are run again with the CertiRocq theory as built by dune, so run
# `dune build theories` first.
set -e

root=$(cd "$(dirname "$0")/.." && pwd)
theories=$root/_build/default/theories

for plugin in plugin cplugin plugin_compcert; do
  tmp=$(mktemp -d)
  dune=$root/plugins/$plugin/dune
  if [ "$plugin" = plugin_compcert ]; then
    gen=$root/plugins/compcert_gen
    # for the architecture of the installed coq-compcert
    arch=$(sed -n 's/^COMPCERT_ARCH=//p' "$(sh "$gen/compcert_config.sh")")
    sh "$gen/extraction.sh" "$root/plugins/plugin/extraction.v" "$gen/directives.v" \
      "$gen/directives_$arch.v" "$gen/roots" "$arch" > "$tmp/extraction.v"
    dune=$gen/compcert.inc
  else
    cp "$root/plugins/$plugin/extraction.v" "$tmp/"
  fi
  (cd "$tmp" &&
    rocq c -Q "$theories" CertiRocq -w -extraction-default-directory extraction.v > /dev/null)
  # The modules that only the extraction for this architecture has are in
  # compcert_gen/extracted_modules_<arch>, which this script does not update: @ARCH_MODULES@
  arch_modules=/dev/null
  [ "$plugin" = plugin_compcert ] && arch_modules=$gen/extracted_modules_$arch
  python3 -I - "$dune" "$tmp" "$arch_modules" <<'EOF'
import os, re, sys
dune, tmp, arch_modules = sys.argv[1:]
arch = open(arch_modules).read().split()
modules = sorted((f[:-3] for f in os.listdir(tmp) if f.endswith(".ml") and f[:-3] not in arch),
                 key=str.lower)
if arch_modules != "/dev/null":
    modules.append("@ARCH_MODULES@")
lines, line = [], ""
for m in modules:
    if line and len(line) + len(m) > 70:
        lines.append(line)
        line = ""
    line = f"{line} {m}" if line else m
lines.append(line)
block = " (extracted_modules\n" + "\n".join("  " + l for l in lines) + ")"
s = open(dune).read()
s, n = re.subn(r" \(extracted_modules[^)]*\)", lambda _: block, s)
assert n == 1, dune
open(dune, "w").write(s)
print(f"{dune}: {len(modules)} extracted modules")
EOF
  rm -rf "$tmp"
done
