#!/usr/bin/env bash
source "$(dirname "$0")/setup.sh"
mapfile -t targets < <(awk 'NF {print "+" $1 ":olean"}' VERIFY/repair-targets.txt VERIFY/second-pass-targets.txt)
test "${#targets[@]}" -gt 0
lake --no-ansi build "${targets[@]}" | tee "$LOGS/repairs-build.log"
echo "PASS: rechecked ${#targets[@]} previously failing modules. This does not certify the main theorem."
