#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
if [[ -f small.xz && ( ! -f witness.xz || ! -f witness2.xz || ! -f slices.xz ) ]]; then python3 -B packbits.py; fi
g++ -std=c++20 -O3 -march=native -Wshadow -fPIC -shared smartcheck.cpp -o smartcheck.so
python3 -B direct.py "$@"
python3 -B direct.py --deep "$@"
python3 -B direct.py --slices "$@"
