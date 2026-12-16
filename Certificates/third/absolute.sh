#!/usr/bin/env bash
# Independent optional result. Rebuild the stationary polynomial tables before use.
set -euo pipefail
cd "$(dirname "$0")/../next/global"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
g++ -O3 -std=c++20 -march=native ../../refs/study/counts/ref/bern.cpp -o bern
g++ -std=c++20 -O3 -march=native -Wall -Wshadow -fPIC -shared proof.cpp -o proof.so
python3 -B exact.py --exact
python3 -B ../../third/absolute.py
