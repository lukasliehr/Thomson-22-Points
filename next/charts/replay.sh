#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
g++ -std=c++20 -O3 -march=native -Wall -Wshadow -fPIC -shared check.cpp -o check.so
python3 -B lengths.py
if [[ ! -f witness.xz ]]; then bash ../regenerate.sh charts; fi
python3 -B store.py
