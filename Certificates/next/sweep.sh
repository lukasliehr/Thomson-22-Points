#!/usr/bin/env bash
# Run in a separate extraction. The existing first-orbit search has its own process.
set -euo pipefail
cd "$(dirname "$0")/.."
dest="${1:-$PWD/sweep}"
case1="${2:?supply the path at which the independent case-1 certificate is expected}"
mkdir -p "$dest"
dest="$(cd "$dest" && pwd)"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
exec >>"$dest/run.log" 2>&1
trap 'rc=$?; if [[ "$rc" -ne 0 ]]; then echo "FAILED $rc" > "$dest/status"; fi' EXIT
date
echo SEARCHING > "$dest/status"
nice -n 5 python3 -B -u next/day.py --run --weak-only --case1 "$case1" --hours 6 --passes 1 --jobs 10 --out "$dest" --tsv "$dest/plan.tsv"
wc -l "$dest/input.txt" "$dest/remaining.txt"
sha256sum "$dest/remaining.txt" "$dest/remaining.g6"
date
echo CHECKED > "$dest/status"
