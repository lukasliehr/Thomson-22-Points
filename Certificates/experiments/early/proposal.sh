#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1
export PATH="$HOME/N16/env/py/bin:$PATH"
cp -r ../candidate/{ref,jac.so,jac.cpp,polish.py,check16.py,reduced.py,compact.py} .
sed -e 's/if saved is not None and abs(pp-185.28753614930758)<1e-7 and gap<1.3e-12 and r1<1e-6:break/if best>185.288:break/' -e 's/best>185.28749/best>185.28754/' ../candidate/trial.py > trial.py
export PYTHONPATH="$PWD/ref/reduction/day/solver"
export RECORD=47
for d in 6 8; do nice -n 16 python -B -u trial.py "second$d" "$d" 8 0 >"second$d.log" & done
wait
