/- Recovery reconstruction: true proper upper classes project to the
same literal lower representative through a proper finite covering.
Nontriviality is reflected by actual covering homotopy lifting. -/
module
public import GeneralMultibrot.ActualALUpperSegmentAction
public import GeneralMultibrot.ActualPrimitiveSegmentClassChain
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.ActualPrimitiveProjectedNontrivial
namespace GeneralMultibrot.ActualALUpperDownProjection
set_option maxHeartbeats 2500000
variable {X ι D:Type}[TopologicalSpace X][T2Space X][FirstCountableTopology X]
variable {Y:Set ℂ}{N:Option D→Filter ℂ}{P:Option D→ℂ→ℂ}{h:Option D→ℝ}
variable (H:Sys Y N P h)(L:LowSystem H)
variable (E:GeneralMultibrot.ActualALUpperProperSegments.MarkedEnds X ι)
open GeneralMultibrot.ActualALUpperProperSegments
variable (F:X→Y)(hF:IsCoveringMap F)(hFp:IsProperMap F)(down:ι→D)

/-- The two true projected tails are geometric inputs, not a new
equivalence relation on classes. The sewn radial construction
must supply them for the *same* representative. -/
def lowerRep (β:Rep E)
    (hStart:∀ε>0,∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→
      (F (β.path t):ℂ)∈P (some (down β.src)) '' S ε)
    (hFinish:∀ε>0,∃r>0,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→
      (F (β.path t):ℂ)∈P (β.tgt.map down) '' S ε):GenuineSegment H L:=
  ⟨F∘β.path,hFp.comp β.proper,
    fun ht=>β.nontriv (covering_reflects_ptriv hF β.proper.continuous ht),
    down β.src,β.tgt.map down,hStart,hFinish⟩

variable (hStart:∀β:Rep E,∀ε>0,∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→
      (F (β.path t):ℂ)∈P (some (down β.src)) '' S ε)
variable (hFinish:∀β:Rep E,∀ε>0,∃r>0,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→
      (F (β.path t):ℂ)∈P (β.tgt.map down) '' S ε)

def sdown:USeg E→Seg H L:=
  Quotient.lift
    (fun β=>ActualPrimitiveSourceSegmentClasses.mk H L
      (lowerRep H L E F hF hFp down β (hStart β) (hFinish β)))
    (fun s t h=>Quotient.sound (proper_map_phom hFp h))

@[simp] theorem actual_sdown_src(s:USeg E):
    src H L (sdown H L E F hF hFp down hStart hFinish s)=down (uSrc E s):=by
  obtain ⟨β⟩:=s
  rfl

@[simp] theorem actual_sdown_tgt(s:USeg E):
    tgt H L (sdown H L E F hF hFp down hStart hFinish s)=(uTgt E s).map down:=by
  obtain ⟨β⟩:=s
  rfl

theorem actual_sdown_literal_mk(β:Rep E):
    sdown H L E F hF hFp down hStart hFinish (ActualALUpperProperSegments.mk E β)=
      ActualPrimitiveSourceSegmentClasses.mk H L
        (lowerRep H L E F hF hFp down β (hStart β) (hFinish β)):=rfl

end GeneralMultibrot.ActualALUpperDownProjection
