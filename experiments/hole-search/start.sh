#!/bin/bash
set -eu
export PATH="$HOME/N16/env/py/bin:$PATH" OPENBLAS_NUM_THREADS=1
g++ -std=c++20 -O3 -march=native -shared -fPIC min.cpp -o min.so
python -B ghost.py .80 8 10 26 p80 >p80.log &
python -B ghost.py .83 9 10 26 p83 >p83.log &
wait
