#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
: "${JOBS:=12}"
g++ -std=c++20 -O3 -march=native star.cpp -llapack -lblas -o star
python -B tables.py 292 | tee supports.log
mkdir -p chunks
split -l 2000 -d -a 3 ../maps/residual.g6 chunks/s
find chunks -name 's???' | sort | xargs -P "$JOBS" -n 1 bash -c 'set -eu; nice -n 15 ./star 292 "$1" "$1.left" 64 >"$1.log"' _
cat chunks/s???.left > remaining.g6
wc -l ../maps/residual.g6 remaining.g6
sha256sum ../maps/residual.g6 remaining.g6
cat chunks/s???.log | awk '/^records/{n+=$2; r+=$4; s+=$6} /^code/{b[$2]+=$4} END{for(i=1;i<=66;i++) if (b[i]) print "code",i,"excluded",b[i];print "total",n,"excluded",r,"unresolved",s;exit !(n==r+s)}'
