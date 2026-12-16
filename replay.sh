#!/usr/bin/env bash
# Keep the original command line available from the project root.
set -euo pipefail
exec bash "$(dirname "$0")/Certificates/replay.sh" "$@"
