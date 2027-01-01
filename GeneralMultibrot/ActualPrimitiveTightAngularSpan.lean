/- Turn a compact containing interval of a true closed angle family
into the smallest such subinterval by actual min/max. Both extrema
are in the family; infinite families have strictly positive span. -/
module
public import GeneralMultibrot.ActualPrimitivePeriodicMajorReturn
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualPrimitiveAngularGapSpan GeneralMultibrot.ActualPrimitivePositivePhaseGapImage
namespace GeneralMultibrot.ActualPrimitiveTightAngularSpan
set_option maxHeartbeats 1000000

theorem actual_tight_angle_span {S:Set ℂ}(hS:IsClosed S)(hI:S.Infinite)
    {a b:ℝ}(hSub:S⊆phaseAngle ''Icc a b):
    ∃l r:ℝ,a≤l∧l<r∧r≤b∧phaseAngle l∈S∧phaseAngle r∈S∧S⊆phaseAngle ''Icc l r:=by
  let V:=phaseAngle ⁻¹'S∩Icc a b
  have hC:Continuous phaseAngle:=by unfold phaseAngle;fun_prop
  have hVc:IsCompact V:=isCompact_Icc.of_isClosed_subset ((hS.preimage hC).inter isClosed_Icc) inter_subset_right
  obtain ⟨w,hw⟩:=hI.nonempty
  obtain ⟨t,ht,he⟩:=hSub hw
  have hVn:V.Nonempty:=⟨t,show phaseAngle t ∈ S from he.symm ▸ hw,ht⟩
  obtain ⟨l,hl,hMin⟩:=hVc.exists_isMinOn hVn continuous_id.continuousOn
  obtain ⟨r,hr,hMax⟩:=hVc.exists_isMaxOn hVn continuous_id.continuousOn
  have hL:l≤r:=hMin hr
  have hContains:S⊆phaseAngle ''Icc l r:=by
    intro z hz
    obtain ⟨s,hs,h⟩:=hSub hz
    have hsV:s∈V:=⟨show phaseAngle s ∈ S from h.symm ▸ hz,hs⟩
    exact ⟨s,⟨hMin hsV,hMax hsV⟩,h⟩
  have hlt:l<r:=lt_of_le_of_ne hL (by
    intro e
    have hh:S⊆{phaseAngle l}:=by
      intro z hz
      obtain ⟨s,hs,h⟩:=hContains hz
      have hs':s=l:=by linarith[hs.1,hs.2,e]
      exact mem_singleton_iff.2 (h.symm.trans (congrArg phaseAngle hs'))
    exact hI ((finite_singleton _).subset hh))
  exact ⟨l,r,hl.2.1,hlt,hr.2.2,hl.1,hr.1,hContains⟩

lemma actual_short_gap_bound_from_span {S:Set ℂ}{l r a b:ℝ}
    (hlr:l≤r)(hWidth:r<l+1)(hS:S⊆phaseAngle ''Icc l r)
    (hl:phaseAngle l∈S)(hr:phaseAngle r∈S)(G:AngleGap S a b):
    shortGapLength a b≤r-l:=by
  rcases actual_gap_length_inner_or_exterior hlr hWidth hS hl hr G with h|h
  · exact (min_le_left _ _).trans h
  · apply (min_le_right _ _).trans
    linarith

end GeneralMultibrot.ActualPrimitiveTightAngularSpan
