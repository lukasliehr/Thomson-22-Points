#!/usr/bin/env bash
# One stronger four-point run on an explicit row subset. The output tree is independent.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(dirname "$here")"
src="${1:-$here/remaining.txt}"
dest="${2:?provide a new output directory}"
mkdir -p "$dest"
dest="$(cd "$dest" && pwd)"
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export PROFILE=spokes LOCAL=1 ENDPTS=1 RIMS=1 GATES=1 RICH=A COMPOUND=2 LEVEL=2 D=4 REDUCE=1 JOBS="${JOBS:-6}"
trap 'rc=$?; if [[ "$rc" -ne 0 ]];then echo "FAILED $rc" > "$dest/status";fi' EXIT
cp "$src" "$dest/input.txt"
date
echo SEARCHING > "$dest/status"
ulimit -v 6200000
rc=0
timeout --kill-after=60s "${LIMIT:-3h}" nice -n 2 bash "$here"/run4.sh "$dest" $(cat "$src") || rc=$?
echo "search exit $rc"
if [[ $rc != 0 && $rc != 124 && $rc != 137 ]];then exit "$rc";fi
echo CHECKING > "$dest/status"
if compgen -G "$dest/proofs/*.xz" >/dev/null;then
    python3 -B -u "$here"/replay.py --proofs "$dest/proofs" --out "$dest" --record --jobs 3
fi
echo CHECKED > "$dest/status"
date
