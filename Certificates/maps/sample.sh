#!/bin/bash
set -euo pipefail
export PATH="$HOME/N16/env/py/bin:$PATH"
gcc -O3 -march=native -DMAXN=24 -DPLUGIN=../sample7.c -o sample7 plantri58/plantri.c
./sample7 -c4 -g 22 0/19 >sample7.g6 2>sample7.log
