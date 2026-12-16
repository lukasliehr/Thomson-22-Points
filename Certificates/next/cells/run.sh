#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p batch
seq 0 39 | xargs -P "${JOBS:-12}" -n 1 bash -c 'set -e; nice -n 5 python3 -B split.py batch 57 1.4 "$1" 40 >batch/p"$1".out' _
cat batch/*.out |awk '{s+=($2=="Y");n++}END{print s,"of",n,"passed"}'
