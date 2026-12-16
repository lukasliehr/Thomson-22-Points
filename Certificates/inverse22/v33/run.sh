#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 -B "$here/chart.py"
python3 -B "$here/fixed.py"
g++ -std=c++20 -O3 "$here/moves.cpp" -o "$build/moves"
(cd "$build" && python3 -B "$here/tables.py")
for band in low high; do
    for near in 0 1; do
        "$build/moves" "$band" "$near" < "$build/$band.dat"
    done
done
echo 'PASS 33 products on the three competing meshes and reference.'
