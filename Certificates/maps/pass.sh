#!/usr/bin/env bash
# First complete rank-three pass, after complete.sh and the verified support table.
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
: "${SCORE:=../spectral/score10}" "${TABLE:=../spectral/finalxp.txt}" "${JOBS:=20}"
echo 'b2a658ce456ceceb2f0fa5c3651f8861877e24acdf077e196cd50cb95f380a8d  '"$TABLE" | sha256sum -c
cat pool?.g6 | sha256sum | grep '^f7ddaea5a17fb7cb07de83180a447db2d3930352f6caf9e7f0b8a4554dd1212d '
mkdir -p batch
cat pool?.g6 | split -l 275000 -d -a 3 - batch/b
export SCORE TABLE
find batch -name 'b???' | sort | xargs -P "$JOBS" -n 1 bash -c 'set -eu; nice -n 15 "$SCORE" "$TABLE" "$1" "$1.left" 24 >"$1.log"' _
cat batch/b???.left > residual.g6
wc -l residual.g6
sha256sum residual.g6
cat batch/b???.log | awk '/^records/{n+=$2; r+=$4; s+=$6} /^round/{b[$2]+=$4} END{for(i=1;i<=24;i++) print "round",i,"excluded",b[i];print "total",n,"excluded",r,"unresolved",s;exit !(n==62083314 && n==r+s)}'
