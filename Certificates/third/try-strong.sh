#!/usr/bin/env bash
# Independent proposal on the last fully labelled all-contact mesh.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
export PYTHONPATH="$here:$here/cones:$here/../next/hybrid"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export LOCAL=1 ENDPTS=1 RIMS=0 GATES=0 RICH=AT COMPOUND=2 REDUCE=1 ANGLE=0 STABILIZE=1 SOLID=1 ROW=264 LEVEL=0
export D="${D:-8}" PROFILE="${PROFILE:-focus}"
export TAG="strong$D$PROFILE"
mkdir -p "$1";cd "$1"
for x in nt jac; do
    g++ -std=c++20 -O3 -march=native -ffast-math -shared -fPIC "$here/../next/hybrid/$x.cpp" -o "$x.so"
done
python3 -B -u "$here"/shl.py
bash "$here"/strong-export.sh "$PWD" "$D" "$PROFILE"
