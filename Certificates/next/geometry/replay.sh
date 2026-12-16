#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
compiler=${CXX:-g++}
python=${PYTHON:-python3}
"$compiler" -std=c++20 -O3 -fPIC -shared certify.cpp -o certify.so
source_dir=../global
if [[ ! -f ../global/poly.bin || ! -f ../global/index.bin || ! -f ../global/basis.bin || ! -f ../global/poly.json ]]; then
    "$compiler" -std=c++20 -O3 ../../refs/study/counts/ref/bern.cpp -o bern
    "$python" -B ../global/exact.py --exact
    source_dir=.
fi
"$python" -B check.py "$source_dir"
