/- Recovery reconstruction: same literal upper vertical subpath
has the true nontrivial upper proper class, and its lower projection
is EXACTLY the already chosen original proper gap. Nontriviality
is not copied without proof and no new homotopy representative is
substituted for the measured path. -/
module
public import GeneralMultibrot.ActualALSewnUpperSegmentFields
public import GeneralMultibrot.ActualALSewnMeasuredUpperFlow
public import GeneralMultibrot.ActualALRawContactRead
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical unitInterval
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitiveProperClassEquiv GeneralMultibrot.ActualPrimitiveProjectedNontrivial
open GeneralMultibrot.ActualALUpperProperSegments GeneralMultibrot.ActualALUpperDownProjection
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem
namespace GeneralMultibrot.ActualALSewnLiteralUpperRep
set_option maxHeartbeats 2300000
variable {X Y:Type}[TopologicalSpace X][T2Space X][CompactlyCoherentSpace X][TopologicalSpace Y]

theorem actual_lift_of_proper_path {F:X→Y}(hF:Continuous F)
    {α:ActualALUpperProperSegments.J→X}{β:ActualALUpperProperSegments.J→Y}
    (hα:Continuous α)(hβ:IsProperMap β)(hEq:F∘α=β):
    IsProperMap α:=by
  refine isProperMap_iff_isCompact_preimage.2 ⟨hα,?_⟩
  intro C hC
  have hCmp:=hβ.isCompact_preimage (hC.image hF)
  exact hCmp.of_isClosed_subset (hC.isClosed.preimage hα) (fun t ht=>⟨α t,ht,by rw[←hEq];rfl⟩)

theorem actual_proper_map_ptriv {F:X→Y}(hF:IsProperMap F)
    {α:ActualALUpperProperSegments.J→X}(hT:PTriv α):PTriv (F∘α):=by
  intro C hC
  obtain ⟨β,hβ,hAvoid⟩:=hT (F⁻¹'C) (hF.isCompact_preimage hC)
  exact ⟨F∘β,proper_map_phom hF hβ,fun t ht=>hAvoid t ht⟩

variable [FirstCountableTopology X]
variable {i D:Type}{Z:Set ℂ}{N:Option D→Filter ℂ}{P:Option D→ℂ→ℂ}{h:Option D→ℝ}
variable (H:Sys Z N P h)(L:LowSystem H)
variable (E:MarkedEnds X i)(F:X→Z)(hF:IsCoveringMap F)(hFp:IsProperMap F)
variable (down:i→D)

/-- Actual upper physical normalized open segment, with both true
side neighborhoods reached by the same closed physical path. -/
def literalUpperRep (β:GenuineSegment H L)(α:ActualALUpperProperSegments.J→X)
    (hα:Continuous α)(hEq:F∘α=β.path)
    (src:i)(tgt:Option i)
    (hStart:∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→α t∈E.near (some src))
    (hFinish:∃r>0,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→α t∈E.near tgt):Rep E:=
  ⟨α,actual_lift_of_proper_path hF.continuous hα β.proper hEq,
    fun ht=>β.nontriv (hEq ▸ actual_proper_map_ptriv hFp ht),
    src,tgt,hStart,hFinish⟩

variable (hStart:∀β:Rep E,∀ε>0,∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→
    (F (β.path t):ℂ)∈P (some (down β.src)) '' S ε)
variable (hFinish:∀β:Rep E,∀ε>0,∃r>0,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→
    (F (β.path t):ℂ)∈P (β.tgt.map down) '' S ε)

theorem actual_literal_upper_rep_down (β:GenuineSegment H L)(γ:Rep E)
    (hEq:F∘γ.path=β.path):
    sdown H L E F hF hFp down hStart hFinish (ActualALUpperProperSegments.mk E γ)=
      ActualPrimitiveSourceSegmentClasses.mk H L β:=by
  apply Quotient.sound
  change PHom (F∘γ.path) β.path
  rw[hEq]
  exact phom_refl β.proper

end GeneralMultibrot.ActualALSewnLiteralUpperRep
