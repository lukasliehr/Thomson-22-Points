#!/bin/bash
set -euo pipefail
g++ -I../cells -std=c++20 -Ofast -march=native -mprefer-vector-width=512 -funroll-loops -fPIC -shared -DFC_GRID=33 slice.cpp -o smart.so &
g++ -O3 -march=native -Wshadow -fPIC -shared -I../cells -std=c++20 ../cells/smartcheck.cpp -o smartcheck.so
wait
