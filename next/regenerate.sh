#!/usr/bin/env bash
# The compact package recreates two large witness streams. Their acceptance
# is by the same exact checkers and must reproduce the archived residuals.
set -euo pipefail
cd "$(dirname "$0")"
export JOBS="${JOBS:-12}"
export LC_ALL=C OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
case "$1" in
global)
    cd global
    bash build.sh 7
    time bash launch.sh
    python3 -B -c 'from stored import save; save()'
    ;;
charts)
    cd charts
    cp ../global/poly.json .
    bash build.sh 9 17
    time bash launch.sh
    python3 -B -c 'from store import compress; compress()'
    ;;
*) exit 2 ;;
esac
