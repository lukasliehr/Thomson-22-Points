#!/usr/bin/env bash
set -eu
for k in "$@"; do
g++ -std=c++20 -Ofast -march=native -mprefer-vector-width=512 -funroll-loops -fPIC -shared -DFC_GRID=$k charts.cpp -o c$k.so &
done
wait
