#!/usr/bin/env bash
# First establish coverage using third/check.sh at the desired replay depth.
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C JOBS="${JOBS:-5}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work"/{hybrid,strong}
cp fourth/{weak,strong}.{txt,g6} "$work/"
python3 -B third/transport.py fourth/pack "$work/quad" --unpack
python3 -B third/combine.py "$work" --jobs "$JOBS"
python3 -B fourth/atlas.py
