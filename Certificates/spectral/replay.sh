#!/usr/bin/env bash
# Build the N22 table used by ../maps/pass.sh. Run from this directory.
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
: "${STUDY:=../refs/study}" "${MAPS:=../maps}"
export STUDY
mkdir -p work
g++ -std=c++20 -O3 -march=native "$STUDY/counts/ref/bern.cpp" -o work/bern
g++ -std=c++20 -O3 -march=native spectral.cpp -llapack -lblas -o score10
python verify.py finalxp.json work/supports.txt 250 .0000007 | tee work/verification.log
echo 'b2a658ce456ceceb2f0fa5c3651f8861877e24acdf077e196cd50cb95f380a8d  work/supports.txt' | sha256sum -c
mv work/supports.txt finalxp.txt
for name in tri22 sample7 pilot; do
    file="$MAPS/$name.g6"
    if test -f "$file"; then
        ./score10 finalxp.txt "$file" "work/$name.left" 24 >"work/$name.log"
        echo "$name"
        tail -n 1 "work/$name.log"
        sha256sum "$file" "work/$name.left"
    fi
done
