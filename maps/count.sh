#!/bin/bash
set -euo pipefail
export PATH="$HOME/N16/env/py/bin:$PATH"
echo 'e78a944116fec9f2c9f5e484206276cc2b0043bae803e9815f4b2683614629b8  plantri58.tar.gz' | sha256sum -c
tar xzf plantri58.tar.gz
gcc -O3 -march=native -DMAXN=24 -DPLUGIN=../census.c -o enum22 plantri58/plantri.c
./enum22 -m5c4 -g 22 >fullerenes.g6 2>full.log
for j in {0..4}; do ./enum22 -c4 -g 22 $j/5 >tri$j.g6 2>tri$j.log & done
wait
cat tri?.g6 >tri22.g6
wc -l *.g6
