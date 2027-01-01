"""Require exactly one axiom report per expected declaration, even under python -O."""
import pathlib, re, sys
expected = re.findall(r"^#print axioms (\S+)\s*$", pathlib.Path(sys.argv[1]).read_text(), re.M)
if not expected or len(expected) != len(set(expected)):
    raise SystemExit("Expected a nonempty list of distinct #print axioms commands")
text = pathlib.Path(sys.argv[2]).read_text()
allowed = {"propext","Classical.choice","Quot.sound"}
if re.search(r"^.*(?:error:|declaration uses .sorry.)", text, re.M):
    raise SystemExit("Lean diagnostic in audit")
for name in expected:
    pat = r"^'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$"
    matches = re.findall(pat, text, re.M)
    if len(matches) != 1:
        raise SystemExit("Missing or ambiguous axiom output for " + name)
    axioms = {x.strip() for x in matches[0].split(",") if x.strip()}
    if axioms - allowed:
        raise SystemExit(f"{name}: unexpected axioms {axioms - allowed}")
print(f"PASS: {len(expected)} declaration(s) checked for allowed axioms")
