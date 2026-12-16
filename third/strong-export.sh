#!/usr/bin/env bash
# Export an existing all-contact iterate for the single remaining all-contact row.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
export PYTHONPATH="$here:$here/cones:$here/../next/hybrid"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export LOCAL=1 ENDPTS=1 RIMS=0 GATES=0 RICH=AT COMPOUND=2 REDUCE=1 ANGLE=0 STABILIZE=1 SOLID=1 ROW=264 LEVEL=0
cd "$1"
export D="$2" PROFILE="$3" TAG="strong$2$3"
test -f "$TAG.pol.npy"
mkdir -p solid
for bits in 26 32 40; do
    python3 -B "$here"/pack4.py "$bits" 264.xz
    if python3 -B "$here"/verify4.py --strong 264.xz; then
        mv 264.xz solid/264.xz
        exit 0
    fi
done
exit 1
