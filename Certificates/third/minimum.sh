#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
export PYTHONPATH="$here:$here/cones:$here/../next/hybrid"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export LOCAL=1 ENDPTS=1 RIMS=1 GATES=1 RICH=A COMPOUND=2 REDUCE=1 ANGLE=0 STABILIZE=1 LEVEL=2 D=4 PROFILE=spokes
cd "$1"
shift
mkdir -p tmp-floor
for i in "$@"; do
    export ROW=$i TAG=tmp-floor/f$i
    cp "job$i.npy" "$TAG.pol.npy"
    python3 -B "$here"/pack4.py 21 tmp-floor/$i.xz
    python3 -B "$here"/low.py tmp-floor/$i.xz
done
