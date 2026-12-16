#!/usr/bin/env bash
# Complete postprocessing, either after all previous screens or at a known cutoff.
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C JOBS="${JOBS:-6}"
case "${1:---new}" in
  --new)
    echo 'Using the supplied 160-weak and four-strong checkpoint as an assumption.'
    time python3 -B next/additional.py ;;
  --checkpoint) time bash next/check_all.sh --checkpoint ;;
  --full) time bash next/check_all.sh ;;
  *) echo 'Usage: bash third/check.sh [--new|--checkpoint|--full]' >&2; exit 2 ;;
esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
source=third/proofs
if [[ -d third/packed ]];then
    source="$work/proposals"
    time python3 -B third/transport.py third/packed "$source" --unpack
fi
time python3 -B third/replay.py --proofs "$source"
python3 -B third/shape.py
