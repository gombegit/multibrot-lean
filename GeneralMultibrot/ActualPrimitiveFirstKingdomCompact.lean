/-
Actual compact nesting at the first noncentral kingdom. A regular
fixed divider sends the critical-gap germ to the characteristic
gap, so a noncentral depth-one departure target inside the old
critical gap avoids the divider in closure. Radial closure forces
avoidance of all original divider rays. The actual pullback source's
closure is therefore strictly inside the original central depth-one
piece; the equipotential side is excluded by the lower cap.
-/
module
public import GeneralMultibrot.ActualPuzzleClosureRay
public import GeneralMultibrot.ActualLocalSectorForward
public import GeneralMultibrot.ActualNiceFirstReturnBranches

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualLocalSectorForward GeneralMultibrot.ActualPuzzleClosureRay
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualCommonSatelliteInitialChoice GeneralMultibrot.ActualCommonFirstKingdomItinerary
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualCommonYoccozItinerary
open GeneralMultibrot.ActualRelativeFirstKingdom
namespace GeneralMultibrot.ActualPrimitiveFirstKingdomCompact
set_option maxHeartbeats 4000000

/-- True local critical sector at a regular fixed divider maps into
the actual characteristic-value sector whose boundary phases are the
images, even if the critical sector has width greater than 1/d. -/
theorem actual_local_critical_gap_to_value_gap {d:ℕ} (hd:2≤d) {c b:ℂ} (hc:c∈multibrotSet d)
    (hFix:criticalIter d c b=b) (hRep:1<‖cycleMultiplier d c b 1‖)
    {A B C D:ℝ} (hAB:A<B) (hB1:B<A+1) (hCD:C<D) (hD1:D<C+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hC:C∈landingAngles d hd c b) (hD:D∈landingAngles d hd c b)
    (hCP:(phaseAngle C)^d=phaseAngle A) (hDP:(phaseAngle D)^d=phaseAngle B):
    ∃ε>0,MapsTo (criticalIter d c) (gapSector hd c b C D∩ball b ε) (gapSector hd c b A B):=by
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 ((phaseAngle_pow C d).trans hCP)
  let B':ℝ:=B+k
  have hR:(d:ℝ)*C<B':=by dsimp [B'];linarith
  have hR1:B'<(d:ℝ)*C+1:=by dsimp [B'];linarith
  have hPhase:phaseAngle ((d:ℝ)*D)=phaseAngle B':=by
    rw [phaseAngle_pow,hDP,show B'=B+(k:ℝ) from rfl,phaseAngle_add_int]
  have hCL:Tendsto (fun t=>physicalStrip hd c (t,C)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hC
  have hDL:Tendsto (fun t=>physicalStrip hd c (t,D)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hD
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,(d:ℝ)*C)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray]
    rw [phaseAngle_pow,hCP];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B')) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray]
    rw [show B'=B+(k:ℝ) from rfl,phaseAngle_add_int];exact hB
  have hReg:deriv ((criticalIter d c)^[1]) b≠0:=by
    rw [deriv_iterate_eq_cycleMultiplier]
    exact norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  obtain ⟨ε,hε,hMap⟩:=local_periodic_sector_forward hd (n:=1) hc hCD hD1
    (by simpa using hR) (by simpa using hR1) (by simpa using hPhase)
    hCL hDL (by simpa using hAL) hBL (by simpa using hFix) hReg
  have hMap':MapsTo (criticalIter d c) (gapSector hd c b C D∩ball b ε) (gapSector hd c b ((d:ℝ)*C) B'):=by
    simpa only [iterate_one,pow_one,gapSector] using hMap
  have he:gapSector hd c b ((d:ℝ)*C) B'=gapSector hd c b A B:=by
    rw [hk,show B'=B+(k:ℝ) from rfl,gapSector_int_shift]
  exact ⟨ε,hε,he ▸ hMap'⟩

/-- Exact central depth-zero piece for the actual critical gap. -/
theorem actual_central_depth_zero_eq_critical_gap {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {C D R:ℝ} (hR:0<R)
    (hG:NextGap (landingAngles d hd c b) C D) (hD1:D<C+1)
    (h0:(0:ℂ)∈gapSector hd c b C D):
    connectedComponentIn (puzzleRegion hd c (actualLandedPhases d hd c b) R) 0=
      sectorBelow hd c C D R b:=by
  have h0K:0∈filledJuliaSet d c:=by
    simpa only [criticalOrbit_zero] using criticalOrbit_in_filled_of_connected hd hc 0
  have h0R:0∈sectorBelow hd c C D R b:=⟨h0,by change greenPotential d c 0<R;rw [greenPotential_zero_of_mem_filled hd h0K];exact hR⟩
  have hEq:puzzleRegion hd c (actualLandedPhases d hd c b) R=(truncatedCuts d hd c {b} R)ᶜ:=by
    rw [puzzleRegion,complete_landed_family_eq_star,truncatedCuts]
    have he:oldCuts d hd c {b}=star d hd c b:=by simp [oldCuts]
    rw [he]
    ext z;simp [outer,not_le,and_comm]
  rw [hEq]
  exact actual_adjacent_single_star_cell hd hc hR hG hD1 h0R

/-- The true central depth-one piece is the entire critical preimage
of the characteristic-value sector. -/
theorem actual_central_depth_one_full_preimage {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {A B R:ℝ} (hR:0<R)
    (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1) (hcS:c∈gapSector hd c b A B):
    connectedComponentIn (puzzleRegion hd c (pulledPhases d 1 (actualLandedPhases d hd c b)) (R/(d:ℝ))) 0=
      criticalIter d c ⁻¹' sectorBelow hd c A B R b:=by
  rw [actual_depth_one_piece_eq_value_preimage hd hc hR hG hB1 hcS]
  let S:=sectorBelow hd c A B R b
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  have hO:IsOpen S:=(dynamical_ray_pair_two_components hd hc hG.2.2.1 hB1 hAL hBL).1.inter
    (isOpen_lt ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const)
  have hC:IsPreconnected S:=actual_truncated_left_sector_preconnected hd hc hG.2.2.1 hB1 hR hAL hBL
  have hcK:c∈filledJuliaSet d c:=by simpa only [criticalOrbit_one_of_pos (by omega:0<d)] using criticalOrbit_in_filled_of_connected hd hc 1
  have hcR:c∈S:=⟨hcS,by change greenPotential d c c<R;rw [greenPotential_zero_of_mem_filled hd hcK];exact hR⟩
  have h0S:0∈criticalIter d c ⁻¹' S:=by
    change criticalIter d c 0∈S
    rwa [PolynomialCovering.criticalIter_zero (by omega:0<d)]
  exact subset_antisymm (connectedComponentIn_subset _ _) ((critical_preimage_connected hd c hO hC hcR).subset_connectedComponentIn h0S subset_rfl)

/-- A depth-one noncentral component located in the old critical gap
cannot approach the old fixed divider in closure. -/
theorem actual_noncentral_depth_one_avoids_divider {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {A B C D R:ℝ} (hR:0<R)
    (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hCrit:NextGap (landingAngles d hd c b) C D) (hD1:D<C+1)
    (hcS:c∈gapSector hd c b A B) (h0:(0:ℂ)∈gapSector hd c b C D)
    (hCP:(phaseAngle C)^d=phaseAngle A) (hDP:(phaseAngle D)^d=phaseAngle B)
    (r:ℕ)
    (hInside:criticalOrbit d c r∈gapSector hd c b C D)
    (hExit:criticalOrbit d c r∉connectedComponentIn
      (puzzleRegion hd c (pulledPhases d 1 (actualLandedPhases d hd c b)) (R/(d:ℝ))) 0):
    b∉closure (connectedComponentIn (puzzleRegion hd c
      (pulledPhases d 1 (actualLandedPhases d hd c b)) (R/(d:ℝ))) (criticalOrbit d c r)):=by
  let Θ:=actualLandedPhases d hd c b
  let B1:=puzzleRegion hd c (pulledPhases d 1 Θ) (R/(d:ℝ))
  let U1:=connectedComponentIn B1 0
  let U0:=connectedComponentIn (puzzleRegion hd c Θ R) 0
  let Z:=connectedComponentIn B1 (criticalOrbit d c r)
  have hFwd:MapsTo (fun z:ℂ=>z^d) Θ Θ:=by
    intro u hu
    have hL:=image_ray_lands hd (globalChart d hd) hc.1 hu.1 1 hu.2
    rw [pow_one,hb.periodic.2] at hL
    exact ⟨by simp [norm_pow,hu.1],hL⟩
  have hTheta0:pulledPhases d 0 Θ=Θ:=by ext u;simp [pulledPhases];exact fun h=>h.1
  have hNest:B1⊆puzzleRegion hd c Θ R:=by
    simpa [B1,hTheta0] using actual_depth_puzzle_region_nested hd c hFwd hR 0
  have hU0Eq:U0=sectorBelow hd c C D R b:=actual_central_depth_zero_eq_critical_gap hd hc.1 hR hCrit hD1 h0
  have hzU0:criticalOrbit d c r∈U0:=by
    rw [hU0Eq]
    exact ⟨hInside,by change greenPotential d c (criticalOrbit d c r)<R;rw [greenPotential_zero_of_mem_filled hd (criticalOrbit_in_filled_of_connected hd hc.1 r)];exact hR⟩
  have hzB1:criticalOrbit d c r∈B1:=by
    simpa only [B1,pow_one] using actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR r 1
  have hZU0:Z⊆U0:=by
    rw [show U0=connectedComponentIn (puzzleRegion hd c Θ R) (criticalOrbit d c r) from connectedComponentIn_eq hzU0]
    exact connectedComponentIn_mono _ hNest
  have hU1Eq:U1=criticalIter d c ⁻¹' sectorBelow hd c A B R b:=
    actual_central_depth_one_full_preimage hd hc.1 hR hG hB1 hcS
  obtain ⟨ε,hε,hLocal⟩:=actual_local_critical_gap_to_value_gap hd hc.1 hb.periodic.2 (hc.2.1 b 1 hb.periodic)
    hG.2.2.1 hB1 hCrit.2.2.1 hD1 hG.1 hG.2.1 hCrit.1 hCrit.2.1 hCP hDP
  intro hCl
  obtain ⟨w,hwBall,hwZ⟩:=mem_closure_iff_nhds.1 hCl _ (ball_mem_nhds b hε)
  have hw0:w∈U0:=hZU0 hwZ
  rw [hU0Eq] at hw0
  have hwV:w∈U1:=by
    rw [hU1Eq]
    refine ⟨hLocal ⟨hw0.1,hwBall⟩,?_⟩
    have he:w∈B1:=connectedComponentIn_subset _ _ hwZ
    have hG:greenPotential d c w<R/(d:ℝ):=he.1
    have hg:=greenPotential_iterate d hd c w 1
    change greenPotential d c (criticalIter d c w)<R
    rw [iterate_one,pow_one] at hg
    rw [hg]
    have hD:0<(d:ℝ):=by positivity
    exact (by rw [mul_comm];exact (lt_div_iff₀ hD).1 hG)
  have hBoth:criticalOrbit d c r∈U1:=by
    have he:U1=connectedComponentIn B1 w:=connectedComponentIn_eq hwV
    have he':Z=connectedComponentIn B1 w:=connectedComponentIn_eq hwZ
    rw [he,←he']
    exact mem_connectedComponentIn hzB1
  exact hExit hBoth

end GeneralMultibrot.ActualPrimitiveFirstKingdomCompact
