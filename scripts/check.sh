#!/usr/bin/env bash
# Check the Lean proofs, metadata and recorded computations without requiring TeX.
set -euo pipefail
cd "$(dirname "$0")/.."

python3 scripts/palomar/check-lean-sources.py
ruby scripts/check_metadata.rb
exec make audit kernel examples algebra
