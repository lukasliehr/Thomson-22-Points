#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
g++ -DSUBDIVIDE -std=c++20 -O3 -march=native -funroll-loops -fPIC -shared kernel.cpp -o lib22_7_stable.so
mkdir -p chunks
split -l 800 -d -a 3 ../finish/full-left.g6 chunks/a
find chunks -name 'a???' | sort | xargs -P "${JOBS:-12}" -n 1 bash -c 'set -eu; nice -n 15 python3 -B strong.py "$1" "$1.left" >"$1.log"' _
cat chunks/a???.left > allstrong.g6
wc -l ../finish/full-left.g6 allstrong.g6
sha256sum ../finish/full-left.g6 allstrong.g6
