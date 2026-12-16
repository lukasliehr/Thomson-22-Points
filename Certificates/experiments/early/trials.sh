#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1 PATH="$HOME/N16/env/py/bin:$PATH"
for k in 6 12 20; do python -B fit.py $k .08 3.0625 0 .50 65;done
