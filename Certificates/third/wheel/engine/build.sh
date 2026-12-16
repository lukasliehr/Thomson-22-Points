#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for x in nt jac; do
    "${CXX:-g++}" -std=c++17 -O3 -march=native -ffast-math -shared -fPIC "$x.cpp" -o "$x.so"
done
