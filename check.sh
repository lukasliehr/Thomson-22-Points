#!/usr/bin/env bash
# Rebuild in temporary space. Assertion failures and mismatched residuals are fatal.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--full|--local|--strong|--weak) ;;
  *) echo 'Usage: bash check.sh [--local|--full|--strong|--weak]' >&2; exit 2 ;;
esac
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C
case "${1:-}" in
    --strong|--weak) ;;
    *)
        python3 -B local/prove.py --wide
        python3 -B candidate/replay.py
        if [[ "${1:-}" == --local ]];then exit 0;fi
        python3 -B maps/geometry.py
        python3 -B families/four.py
        python3 -B verification/audit.py
        bash structure/replay.sh
        bash degrees/replay.sh 475
        bash hole/check.sh
        ;;
esac
work=$(mktemp -d "${TMPDIR:-/tmp}/n22-census-XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export STUDY="$PWD/refs/study"
cp -r local spectral maps finish sieve families "$work/"
compare_run(){
    local f
    for f in "$@"; do
        if ! cmp -s "$work/$f" "$f";then
            echo "Recalculated residual list differs from $f. Check the numerical proposals, graph order and platform." >&2
            exit 1
        fi
        sha256sum "$f"
    done
}
if [[ "${1:-}" != --weak ]];then
    (cd "$work/spectral"; bash replay.sh)
fi
if [[ -z "${1:-}" ]];then
    echo 'PASS analytic prerequisites, local result, labelled candidate graph and reusable supports.'
    echo 'Large census omitted. Use --full for graph generation and all graph screens.'
    exit 0
fi
if [[ "$1" == --full ]];then
    (cd "$work/maps"; bash complete.sh; bash pass.sh)
    compare_run maps/residual.g6
elif [[ "$1" == --strong ]];then
    echo 'Resuming from the archived first-pass list.'
    echo '96f42e0b328a24c89afce2cbd40417b38542291de21ae75e61fc9a03117e60bf  maps/residual.g6' |sha256sum -c
else
    echo 'Resuming from the archived second-pass list.'
    echo 'cf4de35d3e958cd845ab6fbae9851972d138c96758714031692da5bfe6a4199b  finish/remaining.g6' |sha256sum -c
fi
if [[ "$1" != --weak ]];then
    (cd "$work/finish"; bash replay.sh; python3 -B profile.py remaining.g6; bash full.sh)
    compare_run finish/remaining.g6 finish/full-left.g6
    (cd "$work/sieve"; bash replay.sh; bash trees.sh; bash deeper.sh)
    compare_run sieve/allstrong.g6 sieve/strong-open.g6 sieve/strong.g6
    python3 -B endgame/verify.py
fi
if [[ "$1" != --strong ]];then
    (cd "$work/families"; bash replay.sh; bash retry.sh)
    compare_run families/weak.g6 families/weak-open.g6
fi
echo 'PASS selected replay through the archived residual lists. Global exclusions remain open.'
