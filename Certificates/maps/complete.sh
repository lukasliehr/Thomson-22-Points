#!/bin/bash
set -euo pipefail
export PATH="$HOME/N16/env/py/bin:$PATH"
echo 'e78a944116fec9f2c9f5e484206276cc2b0043bae803e9815f4b2683614629b8  plantri58.tar.gz' | sha256sum -c
tar xzf plantri58.tar.gz
gcc -O3 -march=native -DMAXN=24 -DPLUGIN=../screen.c -o screened plantri58/plantri.c
for j in {0..7}; do
  ./screened -c4 -g 22 $j/8 >pool$j.g6 2>pool$j.log &
done
wait
wc -l pool?.g6
cat pool?.g6 | sha256sum
