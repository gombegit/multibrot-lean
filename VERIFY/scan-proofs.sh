#!/usr/bin/env bash
# Use --partial to audit only available, current local artifacts during migration.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 || ( $# == 1 && "$1" == --partial ) ]] || exit 2
python3 - "${1:-}" <<'PY' | lake env lean --run VERIFY/ScanProofs.lean
import pathlib, sys
sys.path.insert(0, 'VERIFY')
from lean_source import declared_names
P = pathlib.Path
targets = [P('GeneralMultibrot.lean'), P('Solution.lean')]
targets.extend(P('GeneralMultibrot').rglob('*.lean'))
targets.extend(P('ported').rglob('*.lean'))
print(f"Expected {len(targets)} project files in the proof tree.", file=sys.stderr)
for p in sorted(targets):
    rel = p.relative_to('ported') if p.parts[0] == 'ported' else p
    path = P('.lake/build/lib/lean') / rel.with_suffix('.olean')
    if not path.is_file() or path.stat().st_mtime < p.stat().st_mtime:
        if sys.argv[1] == '--partial': continue
        raise SystemExit('Missing or outdated artifact for '+str(p))
    print(path, *declared_names(p.read_text()), sep="\t")
PY
