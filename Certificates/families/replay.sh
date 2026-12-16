#!/usr/bin/env bash
# The input concerns meshes with at least one inserted edge.
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
bash build.sh
mkdir -p chunks
split -l 550 -d -a 3 ../finish/remaining.g6 chunks/w
find chunks -name 'w???' | sort | xargs -P "${JOBS:-18}" -n 1 bash -c 'set -eu; nice -n 18 python3 -B run.py "$1" "$1.left" 210 410 400 .24 >"$1.log"' _
bash report.sh
