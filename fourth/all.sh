#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
time bash third/check.sh "${1:---new}"
time bash fourth/check.sh
time python3 -B fourth/inverse.py
