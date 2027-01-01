/- Literal equality of physical source domains (the archipelago
exterior and the actual regular polynomial preimage) preserves the
true source proper class quotient, labels, selected projected class,
and exact finite multiplicity. This is transport across equal sets,
not an identification of unrelated symbolic models. -/
module
public import GeneralMultibrot.ActualPrimitiveSegmentClassChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveSegDomainTransport
set_option maxHeartbeats 2500000
variable {D:Type}{X X':Set ℂ}{N:Option D→Filter ℂ}{P:Option D→ℂ→ℂ}{h:Option D→ℝ}
variable (he:X=X')(H:Sys X N P h)(L:LowSystem H)

include he H in
def sysCast : Sys X' N P h:=he ▸ H

include L in
def lowCast : LowSystem (sysCast he H):=by cases he;exact L

def segmentCast : GenuineSegment H L→GenuineSegment (sysCast he H) (lowCast he H L):=by
  cases he;exact id

def segCast : Seg H L≃Seg (sysCast he H) (lowCast he H L):=by
  cases he;exact Equiv.refl _

@[simp] theorem segment_cast_path (s:GenuineSegment H L)(t:J):
    ((segmentCast he H L s).path t:ℂ)=(s.path t:ℂ):=by cases he;rfl

@[simp] theorem cast_mk (s:GenuineSegment H L):
    segCast he H L (mk H L s)=mk (sysCast he H) (lowCast he H L) (segmentCast he H L s):=by cases he;rfl

@[simp] theorem cast_src (s:Seg H L):
    src (sysCast he H) (lowCast he H L) (segCast he H L s)=src H L s:=by cases he;rfl

@[simp] theorem cast_tgt (s:Seg H L):
    tgt (sysCast he H) (lowCast he H L) (segCast he H L s)=tgt H L s:=by cases he;rfl

variable {ι A:Type}{Y:Set ℂ}{N':ι→Filter ℂ}{Q:ι→ℂ→ℂ}{k:ι→ℝ}
variable (G:Sys Y N' Q k)(R:LowSystem G)(b:A→Arc Q k)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))
    (hY:IsOpen Y)
variable (q:X→Y)(q':X'→Y)(hq:IsProperMap q)(hq':IsProperMap q')
    (hQ:∀x:X,q x=q' ((Homeomorph.setCongr he) x))

include hQ in
/-- The actual projected class is invariant under literal source
domain transport, including omitted classes. -/
theorem cast_proj(s:Seg H L):
    proj H L G R q hq b hneq hY s=
      proj (sysCast he H) (lowCast he H L) G R q' hq' b hneq hY (segCast he H L s):=by
  cases he
  have eq:q=q':=funext (fun x=>hQ x)
  subst q'
  rfl

include hQ in
/-- Therefore the finite count of selected proper source classes
is identical under this literal equality of physical domains. -/
theorem cast_selected_encard (j:D)(α:A):
    {s:Seg H L|src H L s=j∧proj H L G R q hq b hneq hY s=some α}.encard=
    {s:Seg (sysCast he H) (lowCast he H L)|src (sysCast he H) (lowCast he H L) s=j∧
      proj (sysCast he H) (lowCast he H L) G R q' hq' b hneq hY s=some α}.encard:=by
  cases he
  have eq:q=q':=funext (fun x=>hQ x)
  subst q'
  rfl
end GeneralMultibrot.ActualPrimitiveSegDomainTransport
