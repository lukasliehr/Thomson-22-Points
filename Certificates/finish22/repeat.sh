#!/usr/bin/env bash
# Reproduce one proposal and run the independent acceptance test.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tag=${1:?Name from ledger.tsv, without .qx}
export OUT="${OUT:-$(mktemp -d)}"
export D=6 BITS=32
if [[ "$tag" == hh8 ]]; then export D=8; fi
CUTS=$(awk -v key="$tag.qx" '$1==key{print $2}' "$here/ledger.tsv")
if [[ -z "$CUTS" ]]; then echo "Unknown final case $tag" >&2; exit 2; fi
export CUTS
echo "Proposal in $OUT"
SCRIPT=model bash "$here/probe.sh" "$tag"
SCRIPT=export bash "$here/probe.sh" "$tag"
python3 -Bu "$here/verify.py" "$OUT/$tag.qx"
