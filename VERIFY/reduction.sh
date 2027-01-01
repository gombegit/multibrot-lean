#!/usr/bin/env bash
source "$(dirname "$0")/setup.sh"
lake --no-ansi build +GeneralMultibrot.AllDegrees:olean | tee "$LOGS/reduction-build.log"
audit CheckReduction
bash VERIFY/replay.sh reduction
echo "PASS: reduction and degrees zero and one only. The main theorem still requires a full build."
