#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in
  "") time bash check.sh --full ;;
  --checkpoint) echo 'Assuming coverage up to the two earlier lists.' ;;
  *) echo 'Usage: bash next/check_all.sh [--checkpoint]' >&2; exit 2 ;;
esac
time bash next/verify.sh
