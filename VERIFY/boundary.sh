#!/usr/bin/env bash
# Test exactly the last section with its actual declarations, without the unrelated earlier sections.
source "$(dirname "$0")/setup.sh"
lake --no-ansi build +GeneralMultibrot.ActualRepellingPairFiniteCutReduction:olean | tee "$LOGS/boundary-dependencies.log"
source_file=GeneralMultibrot/ActualPrimitiveMixedBoundaryBridge.lean
standalone="$LOGS/CheckBoundary.lean"
python3 - "$source_file" "$standalone" <<'PY'
from pathlib import Path
import hashlib, sys
p, out = map(Path, sys.argv[1:])
source = p.read_bytes()
start = b'\nsection PartActualRepellingBoundaryPairReduction\n'
end = b'\nend PartActualRepellingBoundaryPairReduction'
if source.count(start) != 1 or source.count(end) != 1 or not source.rstrip().endswith(end):
    raise SystemExit("The source layout changed. Inspect the boundary argument.")
argument = source[source.index(start)+1:]
print('Section SHA-256', hashlib.sha256(argument).hexdigest())
header = b"""module
public import GeneralMultibrot.ActualRepellingPairFiniteCutReduction
@[expose] public section
noncomputable section

"""
audit = b"""
#print axioms GeneralMultibrot.ActualRepellingBoundaryPairReduction.complex_interior_connectedNeighborhoods
#print axioms GeneralMultibrot.ActualRepellingBoundaryPairReduction.actual_bad_repelling_boundary_pair
#print axioms GeneralMultibrot.ActualRepellingBoundaryPairReduction.actual_multibrot_lc_of_boundary_repelling_pair_separation
"""
out.write_bytes(header+argument+audit)
PY
lake env lean -DautoImplicit=false "$standalone" | tee "$LOGS/boundary-axioms.log"
python3 VERIFY/check-axioms.py "$standalone" "$LOGS/boundary-axioms.log"
echo "PASS: extracted boundary section only. The full original module and the separation premise require separate proofs."
