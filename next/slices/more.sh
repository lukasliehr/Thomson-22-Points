#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p more
python3 -B - <<'PY' >more/selected
from pathlib import Path
import numpy as np
ids=list(map(int,Path('../cells/weak.txt').read_text().split()))
ids=list(np.random.default_rng(625).permutation(ids))
for i in [8869,15593,14088,15423,15613,10345,10425,15560,6668,7128,7965,15405]:
    print(ids.index(i))
PY
xargs -P "${JOBS:-6}" -n 1 bash -c 'set -e; nice -n 5 python3 -B run.py more 401 0 "$1" 178 178 >more/p"$1".out' _ <more/selected
cat more/*.out |awk '{s+=($2=="Y");n++;cpu+=$8}END{print s,"of",n,"passed, CPU seconds",cpu}'
