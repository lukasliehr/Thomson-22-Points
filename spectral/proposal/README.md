# Optional numerical search

The certificate checker in the parent directory is independent of these files. The search uses NumPy, SciPy and the study's sampled three-point optimizer. It is included to make it possible to adapt the witness to different choices of thresholds. It may produce different dyadic factors on other numerical stacks.

Use the sampled order-22 graphs produced by `maps/sample.sh`. With those records in `../../maps/sample7.g6` and the study package at `../../refs/study`, run from this directory

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python prepare.py
python degree.py setup
python degree.py finalx .004 .334978 .475 .795 12 ../../maps/sample7.g6 .115
python extend.py finalx
python patch.py finalx .004
```

The first two commands create private numerical kernels in `work`. Rerun both before rebuilding those kernels. The third command optimizes a sampled inequality, with targets near representative products for each pair class. It includes a degree-dependent root extension, degree-class Legendre factors and the face determinant constraint. The last two commands round Gram factors and adjust the directional shares with a small sampled linear program. The result is a proposal named `finalxp.json`. Its status is determined by the independent checks in the parent directory. The supplied witness remains unchanged when these commands are run here.
