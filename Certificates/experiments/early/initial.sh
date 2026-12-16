#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PATH="$HOME/N16/env/py/bin:$PATH"
mkdir -p h8
cd h8
cp -r ../degrees/{degrees,valence,counts,threepoint} ./
cp ../degrees/{setup.sh,val.sh} .
cat setup.sh
bash setup.sh
bash val.sh 8 .334978 .795 9 10 13 9 > initial.log
