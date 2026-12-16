#!/usr/bin/env bash
# Post-census checks using the two earlier digests as inputs.
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export JOBS="${JOBS:-6}" LC_ALL=C
sha256sum -c <<'END'
c6611a956fd2317717178ae24e7ed34aa2973c47f150de17b3169300e07e18f1  endgame/strong.g6
d367e47dfd9dc9f08ba18476baf21f608d2b01def741ed24d123edbee12001b9  families/weak-open.g6
END
time python3 -B next/strong/verify.py
if [[ -f next/candidate/case1.xz ]]; then
    time python3 -B next/candidate/check.py 1 2 3 4
else
    time python3 -B next/candidate/check.py 2 3 4
fi
time bash next/global/replay.sh
time bash next/charts/replay.sh
time bash next/cells/replay.sh
(cd next/global && time python3 -B lower.py)
time bash next/last.sh
if [[ -d next/strong/additional ]]; then time python3 -B next/additional.py; fi
echo 'PASS post-census replay through the reported lists.'
