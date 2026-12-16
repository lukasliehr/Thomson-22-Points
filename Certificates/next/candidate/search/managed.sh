#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export PATH="$HOME/N16/env/py/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
export PYTHONPATH="$PWD/ref/reduction/day/solver" CASE=1 D=12 DF=4 STYLE=0 TAG=weak12
ulimit -v 22500000
exec >>weak12.log 2>&1
trap 'rc=$?; if [ "$rc" -ne 0 ]; then echo "FAILED $rc" > weak12.status; fi' EXIT
date
echo SEARCHING >weak12.status
nice -n 10 python -B -u launch.py
echo CHECKING >weak12.status
nice -n 10 python -B -u pack.py weak12 1 12 40 0 product/next/candidate/case1.xz
if nice -n 10 python -B -u product/next/candidate/check.py 1 >weak12.verify.log 2>&1; then
    cat weak12.verify.log
    echo PROVED >weak12.status
else
    cat weak12.verify.log
    if grep -Fq 'assert B > upper' weak12.verify.log; then
        echo OPEN >weak12.status
    else
        exit 1
    fi
fi
date
