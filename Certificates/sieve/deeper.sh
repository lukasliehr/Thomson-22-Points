#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p deeper
split -l 6 -d -a 3 strong-open.g6 deeper/c
find deeper -name 'c???' | sort | xargs -P "${JOBS:-6}" -n 1 bash -c 'set -eu; nice -n 18 python3 -B tree.py "$1" "$1.left" 181 >"$1.log"' _
cat deeper/c???.left > strong.g6
wc -l strong-open.g6 strong.g6
sha256sum strong-open.g6 strong.g6
cat deeper/c???.log | awk '/^proved/{r+=$2; s+=$4; v+=$7}END {print "proved",r,"remaining",s,"verified leaves",v}'
