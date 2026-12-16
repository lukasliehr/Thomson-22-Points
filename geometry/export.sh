#!/bin/bash
# Re-export an existing iterate at another BITS setting.
set -euo pipefail
REUSE=1 bash "$(dirname "$0")/run.sh" "$@"
