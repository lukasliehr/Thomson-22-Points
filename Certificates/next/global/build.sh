#!/bin/bash
set -eu
for k in "$@"; do
g++ -std=c++20 -Ofast -march=native -mprefer-vector-width=512 -funroll-loops -fPIC -shared -DDIM=$k -DGRID=40 grid.cpp -o grid$k-40.so &
done
wait
