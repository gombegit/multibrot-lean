"""Static checks for this repository layout. No claim of Lean elaboration."""
from pathlib import Path
import graphlib, json, os, re, sys
os.chdir(Path(__file__).resolve().parent.parent)
def require(condition, msg):
    if not condition:
        raise SystemExit(msg)
paths = {}
for base in [Path("GeneralMultibrot"),Path("ported"),Path("VERIFY")]:
    for p in base.rglob("*.lean"):
        r = p.relative_to("ported") if base.name=="ported" else p
        paths[".".join(r.with_suffix("").parts)]=p
for p in Path(".").glob("*.lean"):
    paths[p.stem]=p
deps={}
nbytes={}
max_lines=0
order=[]
from lean_source import strip
keywords=re.compile(r'(?<![\w.])(?:sorry|sorryAx|admit|native_decide|axiom|axioms)(?![\w\'])')
for name,p in sorted(paths.items()):
    raw=p.read_bytes()
    lines=len(raw.splitlines())
    nbytes[name]=len(raw)
    max_lines=max(max_lines,lines)
    require(lines<=10000,f"Over 10,000 lines in {p}")
    if name=='Challenge':
        require(lines<=1000 and len(raw)<=102400,"Challenge too large")
    try:
        t=strip(raw.decode())
    except ValueError as e: raise SystemExit(f"{p} {e}")
    require(re.match(r"^\s*module\b",t),f"No module header in {p}")
    flagged=keywords.findall(re.sub(r"#print\s+axioms\b","",t))
    require(flagged==(["sorry","sorry"] if name=="Challenge" else []),f"Review {p} {flagged[:5]}")
    imports=re.findall(r'^(?:public +)?(?:meta +)?import +(?:all +)?([\w.]+)',t,re.M)
    for i in imports:
        require(i in paths or not i.startswith(("GeneralMultibrot","NoWanderingDomains","Carleson")),f"Missing {i} in {p}")
    deps[name]=[i for i in imports if i in paths]
sys.setrecursionlimit(30000)
order=list(graphlib.TopologicalSorter(deps).static_order())
def closure(name):
    seen=set()
    queue=[name]
    while queue:
        n=queue.pop()
        if n not in seen:
            seen.add(n)
            queue.extend(deps[n])
    return seen
main=closure("GeneralMultibrot")
proof=closure("Solution")
density = closure("GeneralMultibrot.DensityProof")
fibers = closure("GeneralMultibrot.FullFiberFinalCandidate")
require(proof==density|{"Solution"},"Unexpected density Solution dependency graph")
require(density <= fibers, "Missing density dependency in the ordinary fiber proof")
require("Challenge" not in proof|fibers and "Solution" not in fibers and not deps["Challenge"],"Check statement isolation")
require(not any(n.startswith("GeneralMultibrot.FullFiber") for n in proof),"Unexpected fiber dependency in density")
used = proof | fibers | main | closure("GeneralMultibrot.AllDegrees") | closure("GeneralMultibrot.DensityBenchmarkBoundary")
require(not {n for n in paths if n not in used and n!="Challenge" and not n.startswith("VERIFY.")},"Unexpected unused module")
c=json.loads(Path("comparator.json").read_text())
require(set(c["permitted_axioms"])=={"propext","Classical.choice","Quot.sound"},"Axiom policy changed")
def declarations(n):
    return [(name," ".join(body.split())) for name,body in re.findall(r'^theorem (\S+)(.*?) :=',paths[n].read_text(),re.M|re.S)]
a,b=declarations("Challenge"),declarations("Solution")
require(a==b and len(a)==2 and [n for n,_ in a]==c["theorem_names"],"Statement text or names differ")
print(f"Static scan passed. {len(paths)} Lean files. Longest file has {max_lines} lines.")
print(f"Entry imports and root: {len(main)} modules, {sum(nbytes[n] for n in main)} source bytes.")
print("Both theorem headers agree. Two statement placeholders in Challenge only. This is not kernel verification.")
