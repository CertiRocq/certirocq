#!/bin/sh
# Checks that the CompCert submodule (its VERSION file is $1), the installed coq-compcert and
# ccomp agree, then prints version.ml.
set -e
fail() { echo "COMPCERT_BACKEND: error: $*" >&2; exit 1; }
[ -f "$1" ] ||
  fail "CompCert submodule missing; run: git submodule update --init submodules/CompCert"
ver=$(sed -n 's/^version=//p' "$1")
config=$(sh "$(dirname "$0")/compcert_config.sh")
get() { sed -n "s/^$1=//p" "$config"; }
[ "$(get COMPCERT_VERSION)" = "$ver" ] ||
  fail "submodule is CompCert $ver, installed coq-compcert is $(get COMPCERT_VERSION)"
target=$(get COMPCERT_ARCH)/$(get COMPCERT_MODEL)/$(get COMPCERT_SYSTEM)
case "$target" in
  x86/64/linux|aarch64/default/linux|aarch64/default/macos) ;;
  *) fail "the targets x86/64/linux, aarch64/default/linux and aarch64/default/macos are supported, not $target (coq-compcert)" ;;
esac
if command -v ccomp >/dev/null; then
  cver=$(ccomp -version | sed -n 's/.*version \([0-9][0-9.]*\).*/\1/p')
  [ "$cver" = "$ver" ] || fail "submodule is CompCert $ver, ccomp is $cver"
fi
printf 'let version = "%s"\nlet buildnr = ""\nlet tag = ""\nlet branch = ""\n' "$ver"
