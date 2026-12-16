# Optional proposal regeneration

The proof reads the stored factors and prices. This directory is only for generating alternatives. Work in the parent directory using NumPy, Python with python-flint and a C++20 compiler. The proposals need the three-point and Legendre tables and 12 binary warm-start streams in `../global/runs/3-part??.bin` produced by the preceding search.

The first solver uses the angular comparison with constant stationary weight 3, no Delaunay multipliers and no weak-rim prices. The extended solver uses the Delaunay identity, extra link prices and a variable stationary weight between zero and six. Both use a smoothed maximum, L-BFGS and discretized three-variable face tests. Round the factors and prices and use the exact verifier before retaining any certificate.

To try a fresh search on the same initial input, use a separate copy of the package since the final command replaces the local witnesses. New numerical searches can yield different survivors.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p angle/runs second
g++ -O3 -std=c++20 -shared -fPIC certify.cpp -o certify.so
for k in 11 17
do
  for f in wt flex
  do
    g++ -Ofast -march=native -std=c++20 -shared -fPIC -DFC_GRID="$k" "search/$f.cpp" -o "$f$k.so"
  done
done
python3 -B -c "from check import *; np.savez('search-cache.npz',**build(GLOBAL))"
seq 0 7 | xargs -P 8 -n 1 bash -c 'python3 -B search/first.py "$1" 8 >angle/runs/"$1".log' _
seq 0 7 | xargs -P 8 -n 1 bash -c 'python3 -B search/worklist.py >second/worker"$1".log' _
python3 -B search/collect.py
bash replay.sh
```
