#!/usr/bin/env bash
# Untrusted proposal. Use verify.py on the resulting file and its prerequisites.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(dirname "$HERE")
export PYTHONPATH="$HERE:$ROOT/third:$ROOT/third/cones:$ROOT/next/hybrid"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export STABILIZE=1 ANGLE=0 PROFILE=spokes D="${D:-4}" COMPOUND=2 ENDPTS=1 DF=4 STYLE=0
export LOCAL=1 REDUCE=1 RIMS=1 GATES=1 RICH=A LEVEL=2 JOIN=2
unset FAR NOD NOSIGN POLAR RESUME
export ROW="$1" TAG="$2"
shift 2
mkdir -p "${OUT:-run}"
cd "${OUT:-run}"
for name in nt jac; do
    if [[ ! -e "$name.so" || "$ROOT/next/hybrid/$name.cpp" -nt "$name.so" ]]; then
        g++ -std=c++20 -O3 -march=native -ffast-math -shared -fPIC \
            "$ROOT/next/hybrid/$name.cpp" -o "$name-$$.so"
        mv "$name-$$.so" "$name.so"
    fi
done
case "${SCRIPT:-search}" in
    search|export) python3 -B -u "$HERE"/"${SCRIPT:-search}".py "$@" ;;
    *) exit 2 ;;
esac
