#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
time bash fourth/all.sh "${1:---new}"
time python3 -B fourth/extra/check.py
