#!/bin/sh
# Prints the path of the compcert.config of the installed coq-compcert: in Rocq's user-contrib,
# or in a directory of ROCQPATH or COQPATH (e.g. with Nix, where each package has its own prefix).
for d in "$(rocq -where)/user-contrib" $(printf '%s:%s' "${ROCQPATH:-}" "${COQPATH:-}" | tr ':' ' '); do
  if [ -f "$d/compcert/compcert.config" ]; then echo "$d/compcert/compcert.config"; exit 0; fi
done
echo "COMPCERT_BACKEND: error: installed coq-compcert not found" >&2
exit 1
