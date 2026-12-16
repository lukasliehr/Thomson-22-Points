#!/usr/bin/env bash
# Rebuild an untrusted proposal and then run the independent acceptance test.
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
export CASE="${1:-1}" D="${2:-12}" DF=4 STYLE=0 TAG="search"
case "$CASE" in 1|2|3|4) ;; *) exit 2;; esac
case "$D" in 4|6|8|10|12) ;; *) exit 2;; esac
here="$(cd "$(dirname "$0")" && pwd)"
out="${3:-$PWD/proposal-$CASE-$D}"
mkdir -p "$out"
cd "$out"
export PYTHONPATH="$here"
"${CXX:-g++}" -std=c++17 -O3 -march=native -ffast-math -shared -fPIC "$here/nt.cpp" -o nt.so
"${CXX:-g++}" -std=c++17 -O3 -march=native -ffast-math -shared -fPIC "$here/jac.cpp" -o jac.so
python -B -u "$here/launch.py" | tee search.log
python -B -u "$here/pack.py" "$TAG" "$CASE" "$D" 40 0 "case$CASE.xz"
PYTHONPATH="$here/.." python -B -u - "case$CASE.xz" "$CASE" <<'PY'
from check import check_graph,Checker
from cut import verify
import sys
verify()
check_graph()
Checker(sys.argv[1],int(sys.argv[2])).check()
PY
