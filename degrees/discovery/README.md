# Optional proposal search

These scripts adapt the one-pole and count solvers of the N17–32 study. None is imported by the proof. Only the exact checks of the JSON files establish inequalities. The proposals can differ with hardware, BLAS, optimizer trajectories, rounding and the choice of starting cuts. The stored JSONs include selected intermediate iterations. A fresh search need not return the same files or pass verification.

With Python, NumPy, SciPy, python-flint and g++ available, work in this directory.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
bash setup.sh
bash val.sh 3 .48 .795 9 10 14 15
bash val.sh 8 .45 .795 8 9 14 10
```

For the degree-seven links, a warm start can be obtained from the support of an inconclusive degree-seven search. In the following commands LINK_WARM is relative to the valence subdirectory. Save the first result before running the second.

```sh
(cd degrees && python search.py 22 7 .45 .8 9 10 7 12 16 0 1 1 650 9)
export LINK_WARM=../degrees/search-22-7-.45-.8-9-10-7-12-16-0-1-1.npz
LINK_ANGLE=.47 bash link.sh 7 5
cp valence/link7_5_1.json trial47.json
LINK_ANGLE=.475 bash link.sh 7 5
```

The count search maximizes an affine combination of m,H,V with a nonnegative multiplier for the energy ceiling. It checks the sampled solution for violations on the triangle domain in angular coordinates, adds cuts and repeats. The last optional argument imports the support of a preceding run. These experiments give starting points for further searches.

```sh
cd counts
python warm.py .47 .795 H free h47 12 20 6 0 18
python warm.py .475 .795 H free h475 12 20 6 0 11 h47
python warm.py .48 .795 H free h48 12 20 6 0 21
python warm.py .47 .795 m Hv m47 12 20 6 0 20
python warm.py .475 .795 m Hv m475 12 20 6 0 15 m47
python warm.py .47 .795 v H v47 12 20 6 0 19
python warm.py .47 .795 v V60 v6047 12 20 6 0 23
python warm.py .475 .795 v V60 v60475 12 20 6 0 15 h47
python warm.py .47 .795 v V54 v5447 12 20 6 0 15
python warm.py .475 .795 v H v475 12 20 6 0 13 v5447
export COUNT_WIDE=1 COUNT_MAX_DEGREE=7
python warm.py .47 .795 v V54 wide5447 12 24 7 3 14 v5447
python warm.py .475 .795 v H0 widev475 12 24 7 3 14 v475
```

To test an alternative proposal, make a copy of the proof package, replace the matching JSON in that copy, and run its replay. The accepted inequalities and integer comparisons are determined by the checker, independent of any diagnostic estimates printed by the search.
