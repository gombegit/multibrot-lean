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
lake --no-ansi build +GeneralMultibrot.DensityProof:olean +GeneralMultibrot.DensityBenchmarkBoundary:olean
audit CheckDensity
lake --no-ansi build +GeneralMultibrot.FullFiberFinalCandidate:olean
audit CheckFullFiber
bash VERIFY/scan-proofs.sh | tee "$LOGS/ScanProofs.log"
echo "PASS: local connectivity, density of hyperbolicity and full parameter fibers. Comparator is separate."
