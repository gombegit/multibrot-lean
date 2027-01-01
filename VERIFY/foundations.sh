#!/usr/bin/env bash
source "$(dirname "$0")/setup.sh"
lake --no-ansi build +GeneralMultibrot.ActualParameterBoettcher:olean +GeneralMultibrot.AllDegrees:olean | tee "$LOGS/foundations.log"
audit Foundations
echo "PASS: foundations only. This does not certify local connectedness in degrees >= 2."
