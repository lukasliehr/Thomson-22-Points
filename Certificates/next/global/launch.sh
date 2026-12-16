#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p runs
seq 0 11 | xargs -P "${JOBS:-12}" -n 1 bash -c 'set -e; nice -n 10 python3 -B run.py "$1" 12 3 >runs/u"$1".log' _
cat runs/u*.log |awk '{s+=($2=="Y");n++}END{print s,"of",n,"passed"}'
