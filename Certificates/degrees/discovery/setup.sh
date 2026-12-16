set -eu
g++ -std=c++20 -O3 -march=native -ffast-math -shared -fPIC counts/mine.cpp -o counts/minelib.so
g++ -std=c++20 -O3 -march=native -shared -fPIC degrees/min.cpp -o degrees/min.so
g++ -std=c++20 -O3 ../counts/ref/bern.cpp -o bern
bash valence/link_build.sh
