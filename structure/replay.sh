#!/usr/bin/env bash
# The formulas are in README.md. Python assertions must be enabled.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
case "${1:-}" in
    ""|--primary) ;;
    *) echo "Use bash replay.sh [--primary]" >&2; exit 2 ;;
esac
(cd separation && python3 check.py 22)
check_crossing() {
    "${CXX:-g++}" -std=c++20 -O3 -DBERN_DEGREE="$1" cross/bern.cpp -o "$work/bern"
    (cd cross && python3 verify.py "$2" "$work/bern")
}
check_crossing 24 cross22.json
if [[ "${1:-}" != --primary ]]; then
    check_crossing 28 cross22_470.json
fi
(cd threepoint && python3 replay.py)
