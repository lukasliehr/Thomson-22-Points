#!/bin/bash
set -eu
cd "$(dirname "$0")"
export ROW="$1" PROFILE="$2" D="$3" DF=4 STYLE=0 TAG="$4" ANGLE=0 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
ulimit -v 2936012
python3 -B -u launch.py >"$TAG.log" 2>&1 || { tail -5 "$TAG.log"; exit 1; }
python3 -B pack.py "$TAG" "$ROW" "$D" 31 0 "$TAG.xz"
python3 -B check.py "$TAG.xz" "$ROW"
