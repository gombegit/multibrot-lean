/-
Genuine strict nesting of the noncentral first kingdom in the
central depth-one puzzle piece, using actual divider avoidance and
closure transport through true polynomial iterates.
-/
module
public import GeneralMultibrot.ActualPrimitiveFirstKingdomCompact

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualPrimitiveFirstKingdomCompact GeneralMultibrot.ActualPuzzleClosureRay
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualCommonFirstKingdomItinerary GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualCommonYoccozItinerary
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualFirstKingdomStrictNesting
set_option maxHeartbeats 4000000

/-- Complete old fixed ray star forward invariant. -/
theorem actual_fixed_star_forward {d:ℕ} (hd:2≤d) {c b:ℂ} (hc:c∈multibrotSet d)
    (hb:ExactPeriodicPoint d c b 1):
    MapsTo (criticalIter d c) (completeRaySet hd c (actualLandedPhases d hd c b))
      (completeRaySet hd c (actualLandedPhases d hd c b)):=by
  intro z hz
  obtain ⟨u,hu,hZ⟩:=hz
  have hu':u^d∈actualLandedPhases d hd c b:=by
    have hL:=image_ray_lands hd (globalChart d hd) hc hu.1 1 hu.2
    rw [pow_one,hb.periodic.2] at hL
    exact ⟨by simp [norm_pow,hu.1],hL⟩
  refine ⟨u^d,hu',?_⟩
  rcases hZ with ⟨t,ht,rfl⟩|hZ
  · exact Or.inl ⟨(d:ℝ)*t,by positivity,(map_ray hd (globalChart d hd) hc hu.1 ht).symm⟩
  · have e:=image_ray_lands hd (globalChart d hd) hc hu.1 1 hZ
    rw [pow_one] at e
    exact Or.inr e

/-- The actual depth-one departure target avoids the COMPLETE old
divider star in closure, not merely the divider vertex. -/
theorem actual_noncentral_target_closure_avoids_old_star {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {A B C D R:ℝ} (hR:0<R) (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hCrit:NextGap (landingAngles d hd c b) C D) (hD1:D<C+1)
    (hcS:c∈gapSector hd c b A B) (h0:(0:ℂ)∈gapSector hd c b C D)
    (hCP:(phaseAngle C)^d=phaseAngle A) (hDP:(phaseAngle D)^d=phaseAngle B) (r:ℕ)
    (hInside:criticalOrbit d c r∈gapSector hd c b C D)
    (hExit:criticalOrbit d c r∉connectedComponentIn
      (puzzleRegion hd c (pulledPhases d 1 (actualLandedPhases d hd c b)) (R/(d:ℝ))) 0):
    Disjoint (closure (connectedComponentIn (puzzleRegion hd c
      (pulledPhases d 1 (actualLandedPhases d hd c b)) (R/(d:ℝ))) (criticalOrbit d c r)))
      (completeRaySet hd c (actualLandedPhases d hd c b)):=by
  have hNo:=actual_noncentral_depth_one_avoids_divider hd hc hb hR hG hB1 hCrit hD1 hcS h0 hCP hDP r hInside hExit
  apply disjoint_left.2
  intro z hzCl hzRay
  obtain ⟨u,hu,⟨t,ht,he⟩|hL⟩:=hzRay
  · have hbCl:=actual_puzzle_component_closure_ray_landing hd hc.1
      (A:=pulledPhases d 1 (actualLandedPhases d hd c b)) (fun v hv=>hv.1)
      (by positivity:0<R/(d:ℝ)) (criticalOrbit_in_filled_of_connected hd hc.1 r)
      hu.1 hu.2 ht (he.symm ▸ hzCl)
    exact hNo hbCl
  · have he:=tendsto_nhds_unique hL hu.2
    exact hNo (he ▸ hzCl)

/-- The actual first kingdom is compactly inside the central depth-one
piece when the first departure lies in the critical depth-zero gap
but is noncentral at depth one. This is a geometric strict nesting
statement and not just a degree or width estimate. -/
theorem actual_noncentral_first_kingdom_closure_inside {d r:ℕ} (hd:2≤d) (hr:0<r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {A B C D R:ℝ} (hR:0<R) (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hCrit:NextGap (landingAngles d hd c b) C D) (hD1:D<C+1)
    (hcS:c∈gapSector hd c b A B) (h0:(0:ℂ)∈gapSector hd c b C D)
    (hCP:(phaseAngle C)^d=phaseAngle A) (hDP:(phaseAngle D)^d=phaseAngle B)
    (hInside:criticalOrbit d c r∈gapSector hd c b C D)
    (hExit:criticalOrbit d c r∉connectedComponentIn
      (puzzleRegion hd c (pulledPhases d 1 (actualLandedPhases d hd c b)) (R/(d:ℝ))) 0):
    closure (firstKingdom hd c b R r) ⊆ connectedComponentIn
      (puzzleRegion hd c (pulledPhases d 1 (actualLandedPhases d hd c b)) (R/(d:ℝ))) 0:=by
  let Θ:=actualLandedPhases d hd c b
  let B1:=puzzleRegion hd c (pulledPhases d 1 Θ) (R/(d:ℝ))
  let U1:=connectedComponentIn B1 0
  let Z:=connectedComponentIn B1 (criticalOrbit d c r)
  let Y:=firstKingdom hd c b R r
  have hNo:Disjoint (closure Z) (completeRaySet hd c Θ):=
    actual_noncentral_target_closure_avoids_old_star hd hc hb hR hG hB1 hCrit hD1 hcS h0 hCP hDP r hInside hExit
  have hFwd:MapsTo (fun z:ℂ=>z^d) Θ Θ:=by
    intro u hu
    have e:=image_ray_lands hd (globalChart d hd) hc.1 hu.1 1 hu.2
    rw [pow_one,hb.periodic.2] at e
    exact ⟨by simp [norm_pow,hu.1],e⟩
  have hDeep(j:ℕ):puzzleRegion hd c (pulledPhases d (1+j) Θ) (R/(d:ℝ)^(1+j))⊆B1:=by
    induction j with
    | zero=>simp [B1]
    | succ j ih=>
      have h:=actual_depth_puzzle_region_nested hd c hFwd hR (1+j)
      exact h.trans ih
  have hYe:Y=connectedComponentIn (puzzleRegion hd c (pulledPhases d (1+r) Θ) (R/(d:ℝ)^(1+r))) 0:=
    actual_first_kingdom_eq_critical_piece hd hc hb.periodic.2 hR r
  have hNest:Y⊆U1:=by rw [hYe];exact connectedComponentIn_mono _ (hDeep r)
  have hVcap:closure Y⊆{z:ℂ|greenPotential d c z≤R/(d:ℝ)^(1+r)}:=by
    apply closure_minimal
    · intro z hz
      rw [hYe] at hz
      have hL:greenPotential d c z<R/(d:ℝ)^(1+r):=(connectedComponentIn_subset _ _ hz).1
      exact hL.le
    · exact isClosed_le ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
  have hCap:R/(d:ℝ)^(1+r)<R/(d:ℝ):=by
    have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
    have hdPow:1<(d:ℝ)^r:=one_lt_pow₀ hdR hr.ne'
    have hdP:(d:ℝ)<(d:ℝ)^(1+r):=by
      rw [pow_add,pow_one]
      simpa only [mul_one] using (mul_lt_mul_of_pos_left hdPow (zero_lt_one.trans hdR))
    exact div_lt_div_of_pos_left hR (by positivity) hdP
  have hFin:=pulledPhases_finite hd (n:=1) (actual_fixed_full_portrait_finite hd hc hb)
  have hB1Open:IsOpen B1:=(actual_puzzle_region_open_bounded hd hc.1 hFin (fun _ hu=>hu.1)
    (fun u hu=>pulled_initial_portrait_lands hd hc.1 hu) (R/(d:ℝ))).1
  have hYImage:((criticalIter d c)^[r]) '' Y⊆Z:=by
    rintro w ⟨z,hz,rfl⟩
    exact (connectedComponentIn_subset _ _ : Y⊆((criticalIter d c)^[r]) ⁻¹' Z) hz
  have hForward:=actual_fixed_star_forward hd hc.1 hb
  intro z hz
  have hzU: z∈closure U1:=closure_mono hNest hz
  have hComp:closure U1⊆U1∪B1ᶜ:=by simpa only [U1,compl_compl] using CutTopology.closure_comp hB1Open.isClosed_compl (0:ℂ)
  rcases hComp hzU with hzU|hzOut
  · exact hzU
  · exfalso
    have hzG:greenPotential d c z<R/(d:ℝ):=(hVcap hz).trans_lt hCap
    have hzCut:z∈completeRaySet hd c (pulledPhases d 1 Θ):=by
      by_contra h
      exact hzOut ⟨hzG,h⟩
    have hzPre:criticalIter d c z∈completeRaySet hd c Θ:=by
      have he:=completeRaySet_preimage_exact hd hc.1 (A:=Θ) (fun u hu=>hu.1) 1
      rw [iterate_one] at he
      exact (he.symm ▸ hzCut : z∈criticalIter d c ⁻¹' completeRaySet hd c Θ)
    have hzImage:(criticalIter d c)^[r] z∈completeRaySet hd c Θ:=by
      have he:=hForward.iterate (r-1) hzPre
      rw [←iterate_succ_apply,show (r-1).succ=r from by omega] at he
      exact he
    have hzCl:((criticalIter d c)^[r]) z∈closure Z:=
      closure_mono hYImage (image_closure_subset_closure_image (return_continuous d c r) ⟨z,hz,rfl⟩)
    exact disjoint_left.1 hNo hzCl hzImage


/-- Stronger initial primitive puzzle property: closure of the first
kingdom at depth 1+r is disjoint from the COMPLETE depth-r cut.
This exact cut avoidance propagates through later positive returns. -/
theorem actual_first_kingdom_closure_avoids_immediate_parent_cut {d r:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {A B C D R:ℝ} (hR:0<R) (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hCrit:NextGap (landingAngles d hd c b) C D) (hD1:D<C+1)
    (hcS:c∈gapSector hd c b A B) (h0:(0:ℂ)∈gapSector hd c b C D)
    (hCP:(phaseAngle C)^d=phaseAngle A) (hDP:(phaseAngle D)^d=phaseAngle B)
    (hInside:criticalOrbit d c r∈gapSector hd c b C D)
    (hExit:criticalOrbit d c r∉connectedComponentIn
      (puzzleRegion hd c (pulledPhases d 1 (actualLandedPhases d hd c b)) (R/(d:ℝ))) 0):
    Disjoint (closure (firstKingdom hd c b R r))
      (completeRaySet hd c (pulledPhases d r (actualLandedPhases d hd c b))):=by
  let Θ:=actualLandedPhases d hd c b
  let Z:=connectedComponentIn (puzzleRegion hd c (pulledPhases d 1 Θ) (R/(d:ℝ))) (criticalOrbit d c r)
  let Y:=firstKingdom hd c b R r
  have hNo:Disjoint (closure Z) (completeRaySet hd c Θ):=
    actual_noncentral_target_closure_avoids_old_star hd hc hb hR hG hB1 hCrit hD1 hcS h0 hCP hDP r hInside hExit
  have hYImage:((criticalIter d c)^[r]) '' Y⊆Z:=by
    rintro w ⟨z,hz,rfl⟩
    exact (connectedComponentIn_subset _ _ : Y⊆((criticalIter d c)^[r]) ⁻¹' Z) hz
  apply disjoint_left.2
  intro z hz hzCut
  have he:=completeRaySet_preimage_exact hd hc.1 (A:=Θ) (fun u hu=>hu.1) r
  have hPre:(criticalIter d c)^[r] z∈completeRaySet hd c Θ:=
    (he.symm ▸ hzCut : z∈((criticalIter d c)^[r]) ⁻¹' completeRaySet hd c Θ)
  have hCl:((criticalIter d c)^[r]) z∈closure Z:=
    closure_mono hYImage (image_closure_subset_closure_image (return_continuous d c r) ⟨z,hz,rfl⟩)
  exact disjoint_left.1 hNo hCl hPre

end GeneralMultibrot.ActualFirstKingdomStrictNesting
