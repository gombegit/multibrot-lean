#!/usr/bin/env bash
set -Eeuo pipefail
source "$(dirname "$0")/setup.sh"
lake --no-ansi build +GeneralMultibrot.DensityProof:olean +GeneralMultibrot.DensityBenchmarkBoundary:olean +Challenge:olean +Solution:olean 2>&1 | tee "$LOGS/density-build.log"
audit CheckDensity
audit CheckSolution
audit CheckAllDegrees
lake env lean --run VERIFY/CompareTypes.lean | tee "$LOGS/CompareTypes.log"
echo "PASS: density of hyperbolicity, comparison types and axiom reports."
lake --no-ansi build +GeneralMultibrot.FullFiberFinalCandidate:olean 2>&1 | tee "$LOGS/fiber-build.log"
audit CheckFullFiber
echo "PASS: triviality of all full parameter fibers and axiom reports."
