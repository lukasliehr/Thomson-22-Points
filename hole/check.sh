#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"${CXX:-g++}" -std=c++20 -O3 bern.cpp -o "$work/bern"
python3 -B check_degree.py "$work/bern" p817.json
