#!/usr/bin/env bash
# Read HANDOFF.md for the starting assumptions of each replay.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 JOBS="${JOBS:-6}"
if (( $# > 1 )); then echo 'Use a single replay depth.' >&2; exit 2; fi
case "${1:---inventory}" in
  --inventory)
    echo 'File and incidence checks only. Energy comparisons are skipped.'
    python3 -B finish9/template.py
    python3 -B continuation/structure.py
    exit ;;
  --four)
    echo 'Assuming the nine-family handoff. Checking the continuation only.'
    python3 -B -u continuation/replay.py
    exit ;;
  --delta)
    echo 'Assuming coverage through the 36 weak and zero strong checkpoint.' ;;
  --new|--checkpoint|--full)
    bash fourth/latest.sh "$1" ;;
  *) echo 'Usage: bash replay.sh [--inventory|--four|--delta|--new|--checkpoint|--full]' >&2; exit 2 ;;
esac
python3 -B finish9/template.py
python3 -B -u finish9/check9.py
python3 -B -u continuation/replay.py
