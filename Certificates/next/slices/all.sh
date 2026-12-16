#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p batch
seq 24 177 | xargs -P "${JOBS:-12}" -n 1 bash -c 'set -e; nice -n 8 python3 -B run.py batch 151 0 "$1" 178 178 >batch/p"$1".out' _
cat batch/*.out |awk '{s+=($2=="Y");n++;cpu+=$8}END{print s,"of",n,"passed, CPU seconds",cpu}'
