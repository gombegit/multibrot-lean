/-
Private all-degree Multibrot development: every actual fine inverse
component has a marked inverse divider, and the complete actual
physical ray list at all its marks is finite and nonempty.
-/
module
public import GeneralMultibrot.ActualFineIslandCompanionPairs
public import GeneralMultibrot.ActualOuterFirstSeparator

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualCompactInverseIslandClopen GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOuterFirstSeparator
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualExactPreimageRayPhase GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.PrimitiveMarkedContacts
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualFineIslandMarkCensus
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false

/-- The genuine compact inverse component contains a preimage of
EVERY prescribed point of the original compact connected target. -/
theorem actual_fine_component_contains_mark {d:ℕ}(hd:2≤d)(c:ℂ)(t:ℕ)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K){z y:ℂ}
    (hz:((criticalIter d c)^[t]) z∈K)(hy:y∈K) :
    ∃v∈connectedComponentIn (((criticalIter d c)^[t]) ⁻¹' K) z,((criticalIter d c)^[t]) v=y := by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let X:=F⁻¹' K
  have hF:Continuous F:=return_continuous d c t
  have hX:IsCompact X:=Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hF) (iterate_preimage_bounded hd c t hK.isBounded)
  haveI:CompactSpace X:=isCompact_iff_compactSpace.1 hX
  haveI:PreconnectedSpace K:=isPreconnected_iff_preconnectedSpace.1 hConn
  let f:X→K:=K.restrictPreimage F
  have hf:Continuous f:=(hF.comp continuous_subtype_val).subtype_mk _
  have hFo:IsOpenMap f:=(iterate_isOpenMap hd c t).restrictPreimage K
  have hFinite(y:K):(f⁻¹' {y}).Finite:=by
    have h:=actual_iterate_finite_fiber hd c t y.1
    exact (h.preimage Subtype.val_injective.injOn).subset fun w hw=>congrArg Subtype.val (mem_singleton_iff.1 hw)
  let z':X:=⟨z,hz⟩
  obtain ⟨v,hv,hvEq⟩:=compact_open_component_onto hf hFo hFinite z' ⟨y,hy⟩
  refine ⟨v,?_,congrArg Subtype.val hvEq⟩
  rw [connectedComponentIn_eq_image (show z∈X from hz)]
  exact ⟨v,hv,rfl⟩

/-- Exact complete physical ray list at the marked inverse divider
set of an actual finite inverse island; no finite-list choice. -/
theorem actual_fine_mark_landing_pairs_finite_nonempty {d t p:ℕ}(hd:2≤d){c z y:ℂ}
    (hc:c∈RepellingInfinite d)(hPer:ExactPeriodicPoint d c y p)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)
    (hz:((criticalIter d c)^[t]) z∈K)(hy:y∈K) :
    let C:=connectedComponentIn (((criticalIter d c)^[t])⁻¹' K) z
    let M:={w∈C|((criticalIter d c)^[t]) w=y}
    M.Finite ∧ M.Nonempty ∧ (actualRayLandingPairs hd c M).Finite ∧ (actualRayLandingPairs hd c M).Nonempty := by
  let C:=connectedComponentIn (((criticalIter d c)^[t])⁻¹' K) z
  let M:={w∈C|((criticalIter d c)^[t]) w=y}
  have hFin:M.Finite:=(actual_iterate_finite_fiber hd c t y).subset fun _ hw=>hw.2
  have hTarget:=full_phases_finite_nonempty hd hc.1 hPer (hc.2.1 _ _ hPer.periodic)
  have hRay:(actualRayLandingPairs hd c M).Finite:=actual_ray_landing_pairs_finite hd hFin (fun w hw=>by
    apply actual_preimage_star_phases_finite (n:=t) hd hc.1
    rw [show (criticalIter d c)^[t] w=y from hw.2]
    exact hTarget.1)
  obtain ⟨w,hw,hwy⟩:=actual_fine_component_contains_mark hd c t hK hConn hz hy
  have hwM:w∈M:=⟨hw,hwy⟩
  obtain ⟨u,hu⟩:=hTarget.2
  obtain ⟨A,hA⟩:=exists_real_angle hu.1
  have hAL:A∈landingAngles d hd c y:=by
    change Tendsto (rayPt (fun (q : ℂ × ℂ) => globalChi d hd q.1 q.2) c (phaseAngle A)) (𝓝[>] 0) (𝓝 y)
    rw [hA]
    exact hu.2
  obtain ⟨B,hB,_⟩:=iterate_preimage_of_landing_ray_exact_phase hd hc.1 hAL (show orbitPoint d c w t=y from hwy)
  exact ⟨hFin,⟨w,hwM⟩,hRay,⟨(phaseAngle B,w),norm_phaseAngle B,hwM,hB⟩⟩

/-- Phase A wrapper for the full physical mark census in EVERY
nonempty actual finite inverse flower component. Only the chosen
base point's genuine F-image membership is needed. -/
theorem actual_state_fine_island_mark_census {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)(i:Fin p)(t:ℕ)(z₀:ℂ)
    (hz:((criticalIter d c)^[t]) z₀∈actualFlower Lnew i) :
    let b:=(criticalIter d c)^[i.val] N.y
    let K:=actualFlower Lnew i
    let C:=connectedComponentIn (((criticalIter d c)^[t])⁻¹' K) z₀
    let M:={z∈C|((criticalIter d c)^[t]) z=b}
    M.Finite ∧ M.Nonempty ∧ (actualRayLandingPairs hd c M).Finite ∧ (actualRayLandingPairs hd c M).Nonempty := by
  obtain ⟨hPer,_⟩:=actual_next_state_anchor hd hq hy Lold Lnew S N
  have hGeo:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G S N hSub i
  exact actual_fine_mark_landing_pairs_finite_nonempty hd hc (exact_periodic_shift hPer i.val)
    hGeo.1 hGeo.2.1 hz hGeo.2.2.1

end GeneralMultibrot.ActualFineIslandMarkCensus
