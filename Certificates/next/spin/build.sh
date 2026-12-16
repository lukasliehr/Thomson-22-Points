set -eu
cd "$(dirname "$0")"
python3 -B builder.py
for src in nt jac; do g++ -std=c++20 -Ofast -march=native -shared -fPIC ../candidate/search/$src.cpp -o $src.so; done
