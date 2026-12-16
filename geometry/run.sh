#!/bin/bash
# D=4 BITS=25 bash geometry/run.sh 5997
set -euo pipefail
module=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$module")
export PYTHONPATH="$module:$root/third:$root/third/cones:$root/next/hybrid"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export STABILIZE=1 ANGLE=0 PROFILE="${PROFILE:-spokes}" D="${D:-4}" COMPOUND=2 ENDPTS=1 DF=4 STYLE=0
export LOCAL=1 REDUCE=1 RIMS=1 GATES=1 RICH=A LEVEL=2
export ROW="${1:?Supply the original weak row number}" TAG="${2:-split-$1}"
out="${OUT:-$root/scratch}"
mkdir -p "$out"
cd "$out"
for x in nt jac; do
    if [[ ! -s "$x.so" || "$root/next/hybrid/$x.cpp" -nt "$x.so" ]]; then
        g++ -std=c++20 -O3 -march=native -ffast-math -shared -fPIC "$root/next/hybrid/$x.cpp" -o "$x-$$.so"
        mv "$x-$$.so" "$x.so"
    fi
done
if [[ ${REUSE:-} == 1 ]]; then
    python3 -B -u "$module/propose.py" | tee "$TAG.export"
else
    python3 -B -u "$module/propose.py" | tee "$TAG.log"
fi
flags=()
if [[ ${FLOOR:-} == 1 ]]; then flags+=(--floor); fi
python3 -B "$module/verify.py" "${flags[@]}" "$ROW.xz" | tee "$TAG.check"
