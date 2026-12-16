#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -B full.py remaining.g6 full-other.g6
mkdir -p chunks2
split -l 800 -d -a 3 full-other.g6 chunks2/f
find chunks2 -name 'f???' | sort | xargs -P "${JOBS:-10}" -n 1 bash -c 'set -eu; nice -n 15 ../spectral/score10 full292.txt "$1" "$1.left" 60 >"$1.log"' _
cat chunks2/f???.left > full-left.g6
wc -l full-other.g6 full-left.g6
sha256sum full-other.g6 full-left.g6
