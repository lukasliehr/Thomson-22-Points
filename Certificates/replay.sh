#!/usr/bin/env bash
# See README.md for the starting hypothesis of each depth.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 JOBS="${JOBS:-5}"
if (( $# > 1 )); then echo 'Use a single replay depth.' >&2; exit 2; fi
depth=${1:---inventory}
case "$depth" in
  --inventory)
    sha256sum --quiet -c MANIFEST.sha256
    python3 -B verification/audit.py
    python3 -B verification/batches.py
    python3 -B verification/check_run.py
    python3 -B verification/endgame.py
    python3 -B finish9/template.py
    python3 -B continuation/structure.py
    python3 -B sparse22/contacts.py
    python3 -B sparse22/two.py
    exec python3 -B finish22/inventory.py ;;
  --direct)
    python3 -B verification/endgame.py
    python3 -B finish22/inventory.py
    printf '%s\n' finish22/proofs/*.qx double22/{lo8,hi8}.qx |
        xargs -P "$JOBS" -n1 python3 -B finish22/direct.py --check
    echo 'PASS second calculation of all ten strict comparisons.'
    exit ;;
  --cell) exec python3 -B cell22/check.py ;;
  --reference) exec python3 -B verification/reference_interval.py ;;
  --four) exec python3 -Bu continuation/replay.py ;;
  --distance)
    python3 -B sparse22/distance.py
    exec python3 -B sparse22/stars.py ;;
  --35) python3 -B inverse22/chart.py; exec python3 -B inverse22/check.py ;;
  --33) python3 -B sparse22/two.py; exec bash inverse22/v33/run.sh ;;
  --shape) exec python3 -Bu sparse22/replay.py --shape ;;
  --two) exec python3 -Bu sparse22/replay.py ;;
  --last)
    echo 'Assuming the verified two-marking checkpoint.' ;;
  --tail|--core)
    echo 'Assuming the four-mesh checkpoint.'
    python3 -Bu sparse22/replay.py --core ;;
  --nine|--delta|--new|--checkpoint|--full)
    case "$depth" in
      --new|--checkpoint|--full) bash fourth/latest.sh "$depth" ;;
      --delta) echo 'Assuming 36 weak and zero all-contact families.' ;;
      --nine) echo 'Assuming nine weak and zero all-contact families.' ;;
    esac
    if [[ "$depth" != --nine ]]; then
        python3 -B finish9/template.py
        python3 -Bu sparse22/from36.py
    fi
    python3 -Bu sparse22/replay.py --core --from-nine ;;
  *) echo 'Usage: bash replay.sh [--inventory|--last|--direct|--reference|--cell|--two|--tail|--nine|--delta|--new|--checkpoint|--full]' >&2; exit 2 ;;
esac
python3 -B finish22/spectrum.py
python3 -B finish22/inventory.py
python3 -Bu finish22/cover.py
python3 -Bu double22/verify.py
echo "PASS both remaining markings excluded. No unresolved competitors under the starting assumptions of $depth."
