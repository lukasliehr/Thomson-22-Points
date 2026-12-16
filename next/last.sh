#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
python3 -B next/hybrid/replay.py --input next/cells/after.g6 --out "$scratch/result" --jobs "${JOBS:-3}"
python3 -B next/status.py "$scratch/result" "$@"
