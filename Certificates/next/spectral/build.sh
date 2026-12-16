#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
python3 geometry.py
g++ -std=c++20 -O3 -march=native -shared -fPIC checkt.cpp -o checkt.so
if [[ "${1:-}" == --proposal ]]; then
    g++ -std=c++20 -Ofast -march=native -shared -fPIC -DKORD=7 tuned.cpp -o tuned.so
fi
