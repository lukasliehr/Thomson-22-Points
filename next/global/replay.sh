#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
g++ -O3 -std=c++20 -march=native ../../refs/study/counts/ref/bern.cpp -o bern
g++ -std=c++20 -O3 -march=native -Wall -Wshadow -fPIC -shared proof.cpp -o proof.so
python3 -B exact.py --exact
if [[ ! -f witness.xz ]]; then bash ../regenerate.sh global; fi
python3 -B stored.py
