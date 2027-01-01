#!/usr/bin/env bash
# A conditional check. The generated file is outside the proof source tree.
source "$(dirname "$0")/setup.sh"
standalone="$LOGS/CheckAssembly.lean"
python3 VERIFY/dispatcher.py "$standalone"
mapfile -t deps < <(awk '/^public import / {print "+" $3 ":olean"}' "$standalone")
lake --no-ansi build "${deps[@]}" | tee "$LOGS/assembly-build.log"
lake env lean -DautoImplicit=false "$standalone" | tee "$LOGS/assembly-axioms.log"
python3 VERIFY/check-axioms.py "$standalone" "$LOGS/assembly-axioms.log"
echo "PASS: conditional assembly only. Primitive and bounded satellite rigidity are hypotheses here."
