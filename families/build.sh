#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for t in mix prices; do g++ -O3 -march=native -funroll-loops -std=c++20 -shared -fPIC "$t.cpp" -o "$t.so"; done
python3 -B run.py build
