"""Generate a conditional test of the final assembly, independent of two rigidity proofs.
The output is never part of the Solution import graph.
"""
from pathlib import Path
from hashlib import sha256
from textwrap import indent
import sys

def source(mod):
    return Path("GeneralMultibrot",mod+".lean").read_text()

a=source("ActualPrimitiveStandaloneEndpointRigidity")
b=source("ActualH4BalancedRawTailDirectRigidity")
c=source("ActualPrimitiveStandaloneActualGeneratorRigidity")
d=source("ActualGeneralMultibrotLocalConnectedDirect")
for text in [a,b,c,d]:
    print("Input SHA-256",sha256(text.encode()).hexdigest())

def premise(text,name):
    head=text.split("theorem "+name+" ",1)[1].split(":=by",1)[0].strip()
    binders, conclusion=head.rsplit(":",1)
    if conclusion != "a=b" or not binders.endswith(")"):
        raise ValueError("The rigidity statement has changed")
    return "    ("+name+" : ∀ "+binders+", "+conclusion+")\n"

imports=[x for x in d.splitlines() if x.startswith("public import ") and not x.endswith(("ActualPrimitiveStandaloneActualGeneratorRigidity","ActualH4BalancedRawTailDirectRigidity"))]
imports+=["public import GeneralMultibrot."+n for n in ("ActualAKLSIdentityDividingEndpointCensus","ActualPrimitiveMixedBoundaryBridge","ActualGRStageSemicontinuity")]
header=d[d.index("@[expose]"):d.index("open GeneralMultibrot.ActualPrimitiveStandaloneActualGeneratorRigidity")]
generator=c[c.index("theorem actual_generator_stop"):c.index("\nend GeneralMultibrot.")].strip()
dispatch=d.split("LocallyConnectedSpace (multibrotSet d):=by\n",1)[1].split("\nend GeneralMultibrot.",1)[0]
name="GeneralMultibrot.Verification.conditional_assembly"
out="module\n"+"\n".join(imports)+"\n"+header+"""
open GeneralMultibrot.ActualPeriodicLandingClosureInvariant
open GeneralMultibrot.ActualGRStageSemicontinuity (stageZeroSurvivor)
open GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualAKLSIdentityDividingEndpointCensus
theorem """+name+"\n"
out+=premise(a,"actual_marked_primitive_pair_rigid_from_left_endpoint_closure")
out+=premise(b,"actual_bounded_exact_raw_tail_rigidity_from_balanced_only")
out+="    {d:ℕ}(hd:2≤d) : LocallyConnectedSpace (multibrotSet d) := by\n"
out+=indent(generator.replace("theorem ","have ",1),"  ")+"\n"+dispatch
out+="\n#check "+name+"\n#print axioms "+name+"\n"
Path(sys.argv[1]).write_text(out)
