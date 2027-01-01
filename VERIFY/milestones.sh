#!/usr/bin/env bash
source "$(dirname "$0")/setup.sh"
mapfile -t targets < <(awk '/^import / {print "+" $2 ":olean"}' VERIFY/CheckMilestones.lean VERIFY/CheckPorted.lean)
test "${#targets[@]}" -gt 0
lake --no-ansi build "${targets[@]}" | tee "$LOGS/milestones-build.log"
audit CheckMilestones
audit CheckPorted
echo "PASS: selected intermediate results only. This does not certify the main theorem."
