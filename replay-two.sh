#!/usr/bin/env bash
# The hypotheses of each entry point are in HANDOFF.md.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 JOBS="${JOBS:-6}"
if (( $# > 1 )); then echo 'Use a single replay depth.' >&2; exit 2; fi
case "${1:---inventory}" in
  --inventory)
    sha256sum --quiet -c INPUTS.sha256 CONTINUATION.sha256 SPARSE.sha256
    bash replay-four.sh --inventory
    python3 -B sparse22/contacts.py
    python3 -B sparse22/two.py
    echo 'PASS checksums and graph structure. Energy inequalities skipped.'
    exit ;;
  --four) exec bash replay-four.sh --four ;;
  --distance)
    python3 -B sparse22/distance.py
    exec python3 -B sparse22/stars.py ;;
  --35) python3 -B inverse22/chart.py; exec python3 -B inverse22/check.py ;;
  --33) python3 -B sparse22/two.py; exec bash inverse22/v33/run.sh ;;
  --shape|--core)
    echo 'Assuming the verified four-mesh checkpoint. Energy floors skipped.'
    exec python3 -Bu sparse22/replay.py "$1" ;;
  --tail)
    echo 'Assuming the verified four-mesh checkpoint.'
    exec python3 -Bu sparse22/replay.py ;;
  --nine)
    echo 'Assuming nine weak and zero all-contact families.'
    exec python3 -Bu sparse22/replay.py --from-nine ;;
  --delta) echo 'Assuming 36 weak and zero all-contact families.' ;;
  --new|--checkpoint|--full) bash fourth/latest.sh "$1" ;;
  *) echo 'Usage: bash replay.sh [--inventory|--four|--35|--33|--distance|--shape|--core|--tail|--nine|--delta|--new|--checkpoint|--full]' >&2; exit 2 ;;
esac
python3 -B finish9/template.py
python3 -Bu sparse22/from36.py
exec python3 -Bu sparse22/replay.py --from-nine
