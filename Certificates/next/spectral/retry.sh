#!/usr/bin/env bash
# Continue discovery only after store.sh.
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
: "${JOBS:=6}" "${WORK:=retries}"
mkdir -p "$WORK"
split -l 19 -d -a 4 stored.txt "$WORK/w"
find "$WORK" -name 'w????' | sort | xargs -P "$JOBS" -n 1 bash -c 'set -eu; python3 -B capture.py "$1" "$1" 0 760 1790 3 0 > "$1.log"' _
cat "$WORK"/w????.left > final-left.txt
cat "$WORK"/w????.log | awk '/^tested/{a+=$2; b+=$6; c+=$8; if(!d||d>$10)d=$10} END{print "tested",a,"verified",b,"open",c,"minimum",d;exit !(a==b+c)}'
python3 -B merge.py "$WORK"
python3 -B witness.py merged.xz final-left.txt
sha256sum merged.xz final-left.txt
