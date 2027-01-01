#!/usr/bin/env bash
# Run from the repository root after fetching pinned dependencies and Mathlib's cache.
# The registry accepts a small fixed set of JSON fields. Add local kernel paths only
# to a temporary copy. This local run requires all three checkers to succeed.
set -euo pipefail
if [[ -n "${LEAN_BIN:-}" ]]; then
  export PATH="$LEAN_BIN:$PATH"
elif ! command -v lean >/dev/null; then
  export PATH="${MULTIBROT_TOOLS:-$PWD/.verify-tools}/lean-4.37.1-linux/bin:$PATH"
fi
for tool in bwrap git python3 lean lake; do
  command -v "$tool" >/dev/null || { echo "Missing prerequisite: $tool" >&2; exit 2; }
done
test -f lake-manifest.json && test -f comparator.json || {
  echo 'Run from the project root with a committed manifest and comparator.json.' >&2
  exit 2
}
config="$(mktemp)"
trap 'rm -f -- "$config"' EXIT
python3 - "$config" "$(lean --print-prefix)" <<'PY'
import json
import os
from pathlib import Path
import sys

cfg = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
permitted_keys = {"challenge_module", "solution_module", "theorem_names", "definition_names",
                  "permitted_axioms", "enable_nanoda"}
extra = set(cfg) - permitted_keys
if extra:
    raise SystemExit(f"Unsupported submission fields: {sorted(extra)}")
cfg.pop("enable_nanoda", None)
bin_dir = Path(sys.argv[2]) / "bin"
checks = {"con-ron": bin_dir / "con-ron", "nanoda": bin_dir / "nanoda_bin"}
for p in (*checks.values(), bin_dir / "leanexport", bin_dir / "leanchecker"):
    if not p.is_file() or not os.access(p, os.X_OK):
        raise SystemExit(f"Missing toolchain executable: {p}")
cfg["external_kernels"] = {key: [str(path)] for key, path in checks.items()}
Path(sys.argv[1]).write_text(json.dumps(cfg), encoding="utf-8")
PY
lake comparator --config="$config"
