#!/bin/bash
set -eu
export PATH="$HOME/N16/env/py/bin:$PATH" OPENBLAS_NUM_THREADS=1
python -B prepare.py 22 6
for p in '470 795 470 470 470' '470 795 470 40 360' '310 795 470 40 360' '470 795 470 -80 260'; do
    python -B z22.py fullerenes $p tight
done
python -B z22.py tri22 470 795 470 470 470 make plain.xz
python -B z22.py tri22 470 795 470 40 360 make
