#!/usr/bin/env bash
source "$(dirname "$0")/setup.sh"
lake --no-ansi build +GeneralMultibrot.AllDegrees:olean | tee "$LOGS/reduction-build.log"
audit CheckReduction
lake --no-ansi build +GeneralMultibrot:olean | tee "$LOGS/build-entry.log"
audit CheckMultibrot
audit CheckBranches
audit CheckAnalytic
audit CheckBanach
lake --no-ansi build | tee "$LOGS/build-package.log"
lake --no-ansi build Solution | tee "$LOGS/build-solution.log"
audit CheckSolution
audit CheckAllDegrees
lake --no-ansi build Challenge | tee "$LOGS/build-challenge.log"
lake env lean --run VERIFY/CompareTypes.lean | tee "$LOGS/CompareTypes.log"
bash VERIFY/scan-proofs.sh | tee "$LOGS/ScanProofs.log"
echo "PASS: full project, bounded-orbit and all-degrees results, and Solution axiom audits. Comparator is separate."
