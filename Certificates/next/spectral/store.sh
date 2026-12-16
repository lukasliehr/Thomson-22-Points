#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
: "${JOBS:=6}" "${SOURCE:=../global/indices.txt}" "${WORK:=stored}"
mkdir -p "$WORK"
split -l 42 -d -a 4 "$SOURCE" "$WORK/w"
find "$WORK" -name 'w????' | sort | xargs -P "$JOBS" -n 1 bash -c 'set -eu; python3 -B capture.py "$1" "$1" 0 250 650 3 0 > "$1.log"' _
cat "$WORK"/w????.left > stored.txt
cat "$WORK"/w????.proof | xz -T1 -5 -c > first.xz
cat "$WORK"/w????.log | awk '/^tested/{a+=$2; b+=$6; c+=$8; if(!d||d>$10)d=$10} END{print "tested",a,"verified",b,"open",c,"minimum",d;exit !(a==b+c)}'
python3 -B witness.py first.xz stored.txt
sha256sum first.xz stored.txt
