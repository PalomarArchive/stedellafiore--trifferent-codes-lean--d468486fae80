#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build
lake env lean CheckAxioms.lean
