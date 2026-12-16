#!/usr/bin/env bash
# Run a proposal search and independently check each new export.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
export PYTHONPATH="$HERE:$HERE/cones:$HERE/../next/hybrid"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export STABILIZE=1 ANGLE=0 PROFILE="${PROFILE:-focus}" D="${D:-4}" COMPOUND="${COMPOUND:-12}" ENDPTS=1 DF=4 STYLE=0
out="$1"; shift; mkdir -p "$out"; cd "$out"; mkdir -p logs proofs
for x in nt jac; do
    g++ -std=c++20 -O3 -march=native -ffast-math -shared -fPIC "$HERE/../next/hybrid/$x.cpp" -o "$x.so"
done
export HERE
printf '%s\n' "$@" | xargs -P "${JOBS:-4}" -n 1 bash -c '
set -eu
export ROW="$1" TAG="job$1"
if [[ -f proofs/"$ROW".xz ]]; then python3 -B "$HERE"/verify4.py proofs/"$ROW".xz; exit 0; fi
if ! python3 -B -u "$HERE"/fhl.py >logs/"$ROW".log 2>&1;then echo "$ROW open";exit 0;fi
for k in 23 31 40; do
    if python3 -B "$HERE"/pack4.py "$k" "$ROW".xz >>logs/"$ROW".log 2>&1 && python3 -B "$HERE"/verify4.py "$ROW".xz >logs/"$ROW".check 2>&1; then
        mv "$ROW".xz proofs/"$ROW".xz
        echo "$ROW checked"
        exit 0
    fi
done
echo "$ROW no accepted export"
' _
