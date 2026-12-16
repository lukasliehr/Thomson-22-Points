#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p trees
split -l 67 -d -a 3 allstrong.g6 trees/b
find trees -name 'b???' | sort | xargs -P "${JOBS:-6}" -n 1 bash -c 'set -eu; nice -n 15 python3 -B tree.py "$1" "$1.left" 11 >"$1.log"' _
cat trees/b???.left > strong-open.g6
wc -l allstrong.g6 strong-open.g6
sha256sum allstrong.g6 strong-open.g6
cat trees/b???.log | awk '/^proved/{r+=$2; s+=$4; v+=$7}END {print "proved",r,"remaining",s,"verified leaves",v}'
