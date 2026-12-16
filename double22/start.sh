#!/bin/bash
set -eu
d=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$d")
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 STABILIZE=1
mkdir -p "$root/scratch"
cd "$root/scratch"
for x in nt jac; do
    if [[ ! -s "$x.so" || "$root/next/hybrid/$x.cpp" -nt "$x.so" ]]; then
        g++ -std=c++20 -O3 -march=native -ffast-math -shared -fPIC "$root/next/hybrid/$x.cpp" -o "$x-$$.so"
        mv "$x-$$.so" "$x.so"
    fi
done
export TAG=$1
python3 -B -u "$d/solve.py"
