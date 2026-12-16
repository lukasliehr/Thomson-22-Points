#!/bin/bash
set -euo pipefail
g++ -std=c++20 -Ofast -march=native -mprefer-vector-width=512 -funroll-loops -fPIC -shared -DFC_GRID=33 smart.cpp -o smart.so &
g++ -O3 -march=native -Wshadow -fPIC -shared -std=c++20 smartcheck.cpp -o smartcheck.so
wait
