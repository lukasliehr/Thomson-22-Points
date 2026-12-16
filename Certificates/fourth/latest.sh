#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
time bash fourth/current.sh "${1:---new}"
time python3 -B fourth/later/replay.py
python3 -B fourth/later/two.py
