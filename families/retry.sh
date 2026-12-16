#!/usr/bin/env bash
# More proposal iterations using the same theorem and verifier.
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p again
split -l 160 -d -a 3 weak.g6 again/w
find again -name 'w???' | sort | xargs -P "${JOBS:-18}" -n 1 bash -c 'set -eu; nice -n 18 python3 -B run.py "$1" "$1.left" 310 900 1100 .24 >"$1.log"' _
bash report.sh weak.g6 again weak-open.g6
