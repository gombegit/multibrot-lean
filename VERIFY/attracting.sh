#!/usr/bin/env bash
source "$(dirname "$0")/setup.sh"
lake --no-ansi build +GeneralMultibrot.ActualParameterCensus:olean +GeneralMultibrot.ActualRationalFibers:olean | tee "$LOGS/attracting-build.log"
audit CheckAttracting
bash VERIFY/replay.sh attracting
echo "PASS: attracting parameters, classification and conditional reduction. The two remaining classes need additional arguments."
