#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p deeper
seq 0 204 | xargs -P "${JOBS:-18}" -n 1 bash -c 'set -e; nice -n 10 python3 -B extend.py deeper 169 5000 "$1" 205 >deeper/p"$1".out' _
cat deeper/*.out |awk '{s+=($2=="Y");n++;cpu+=$8}END{print s,"of",n,"passed, CPU seconds",cpu}'
