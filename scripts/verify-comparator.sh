#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for cmd in bwrap lake lean python3; do
  command -v "$cmd" >/dev/null || { echo "Missing required tool: $cmd" >&2; exit 1; }
done
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$tool" || { echo "Missing bundled tool: $tool" >&2; exit 1; }
done
config=$(mktemp "${TMPDIR:-/tmp}/trifferent-comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 - "$config" "$prefix" <<'PY'
import json, sys
from pathlib import Path
config=json.loads(Path('comparator.json').read_text())
config.pop('enable_nanoda', None)
config['external_kernels']={name:[str(Path(sys.argv[2])/'bin'/binary)] for name,binary in [('nanoda','nanoda_bin'),('con-ron','con-ron')]}
Path(sys.argv[1]).write_text(json.dumps(config,indent=2)+'\n')
PY
lake comparator --config "$config"
