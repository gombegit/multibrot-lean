#!/usr/bin/env bash
source "$(dirname "$0")/setup.sh"
lake --no-ansi build +GeneralMultibrot.ActualRepellingPairFiniteCutReduction:olean | tee "$LOGS/local-cases.log"
audit CheckLocalCases
echo "PASS: local cases and reductions only. Separation is an explicit premise."
