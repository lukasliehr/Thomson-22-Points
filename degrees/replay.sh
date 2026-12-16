#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
exe=$(mktemp "$PWD/bern.XXXXXX")
trap 'rm -f -- "$exe"' EXIT
"${CXX:-g++}" -std=c++20 -O3 counts/ref/bern.cpp -o "$exe"
"${PYTHON:-python3}" -B replay.py "$exe" "$@"
