#!/usr/bin/env bash
# The no-argument interface remains a full Lean build and axiom audit.
set -euo pipefail
exec python3 -IB "$(dirname "$0")/replay/main.py" "$@"
