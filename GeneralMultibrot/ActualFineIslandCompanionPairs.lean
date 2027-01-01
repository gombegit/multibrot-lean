/-
Private general-degree Multibrot. AL4.3: for every global physical
ray at every actual finite inverse-island cusp, a companion true ray
has occupied sides in that exact fine island. Actual local openness,
regular sector maps, and compact preimage component isolation give
the two-sided transfer; no LC or model cusp assumption.
-/
module
public import GeneralMultibrot.ActualCompactInverseIslandClopen
public import GeneralMultibrot.ActualPhaseAFlowerGrowth
public import GeneralMultibrot.ActualArbitraryPairTwoSided
public import GeneralMultibrot.ActualRegularGapImage
public import GeneralMultibrot.CanonicalActualFiniteRayMarks

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualPositivePhaseAttachment
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualRelativeMarkedChildGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRegularAttachmentSides GeneralMultibrot.ActualArbitraryPairTwoSided
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualExactPreimageRayPhase
open GeneralMultibrot.ActualRegularGapImage GeneralMultibrot.ActualCompactInverseIslandClopen
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualFineIslandCompanionPairs
set_option maxHeartbeats 2400000

/-- The actual entire next-level periodic flower occupies each
actual complete adjacent sector at its genuine periodic common
divider. Consequently every true physical ray has a companion
with approaching material on BOTH sides of this exact flower. -/
theorem actual_state_whole_flower_companion {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}{X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)(i:Fin p) :
    let b:=(criticalIter d c)^[i.val] N.y
    let K:=actualFlower Lnew i
    (∀A∈landingAngles d hd c b,∃B:ℝ,NextGap (landingAngles d hd c b) A B∧B<A+1)∧
    (∀A B:ℝ,A<B→B<A+1→A∈landingAngles d hd c b→B∈landingAngles d hd c b→
      b∈closure (K∩inside hd c b A B)∧b∈closure (K∩outside hd c b A B)) := by
  let f:=criticalIter d c
  let b:=f^[i.val] N.y
  let K:=actualFlower Lnew i
  let C:=fun j:Fin q=>f^[j.val*p+i.val+1] '' littleFill Lnew
  obtain ⟨hpN,hyN⟩:=actual_next_state_anchor hd hq hy Lold Lnew S N
  have hGeo:=actual_relative_marked_children_geometry hd hq i.isLt hc hpN Lold Lnew
    O.Ueq O.Vconn O.Vbounded O.zero G.Ueq G.Vconn G.Vbounded G.Vfull G.skip G.zero hSub hyN N.gap.1 N.phaseFixed N.phaseMinimal
  obtain ⟨L,R,hGap,hInj,hCov,hSide⟩:=hGeo.2.1
  have hNext(A:ℝ)(hA:A∈landingAngles d hd c b):∃B:ℝ,NextGap (landingAngles d hd c b) A B∧B<A+1:=by
    obtain ⟨j,hj⟩:=hCov A hA
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 hj
    have hShift:=nextGap_shift (fun _ hz k=>landingAngles_add_int hz k) (hGap j).1 k
    refine ⟨R j+k,?_,by linarith [(hGap j).2]⟩
    rw [hk]
    exact hShift
  have hAdj(A B:ℝ)(hAB:NextGap (landingAngles d hd c b) A B)(hB1:B<A+1):
      b∈closure (K∩inside hd c b A B) := by
    obtain ⟨j,hj⟩:=hCov A hAB.1
    have hE:=actual_adjacent_sector_eq_of_left_phase_eq hd hAB (hGap j).1 hj
    have hBC:b∈closure (C j\{b}):=
      closure_puncture_of_connected_nontrivial (hGeo.1 j).2.2.2.1 (hGeo.1 j).2.1 (hGeo.1 j).2.2.2.2
    apply closure_mono _ hBC
    intro z hz
    refine ⟨mem_iUnion.2 ⟨j,hz.1⟩,?_⟩
    change z∈connectedComponentIn (actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ _
    rw [hE]
    exact hSide j hz
  exact ⟨hNext,fun A B hAB hB1 hA hB=>actual_arbitrary_pair_two_sided_from_adjacent hd hc.1
    (fun A hA=>by obtain ⟨B,hB,_⟩:=hNext A hA;exact ⟨B,hB⟩) hAdj hAB hB1 hA hB⟩

/-- Actual complete fine inverse island: genuinely occupied target
sides pull back to both actual source sides of this very component. -/
theorem actual_fine_island_pair_two_sided {d t:ℕ}(hd:2≤d){c z y:ℂ}
    (hc:c∈multibrotSet d)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)(hKF:K⊆filledJuliaSet d c)
    (hyK:y∈K)(hz:(criticalIter d c)^[t] z=y)
    (hReg:deriv ((criticalIter d c)^[t]) z≠0)
    {A B R:ℝ}(hAB:A<B)(hB1:B<A+1)(hR:(d:ℝ)^t*A<R)(hR1:R<(d:ℝ)^t*A+1)
    (hPhase:phaseAngle ((d:ℝ)^t*B)=phaseAngle R)
    (hA:A∈landingAngles d hd c z)(hB:B∈landingAngles d hd c z)
    (hA':(d:ℝ)^t*A∈landingAngles d hd c y)(hB':R∈landingAngles d hd c y)
    (hU:y∈closure (K∩inside hd c y ((d:ℝ)^t*A) R))
    (hW:y∈closure (K∩outside hd c y ((d:ℝ)^t*A) R)) :
    let C:=connectedComponentIn (((criticalIter d c)^[t])⁻¹' K) z
    z∈closure (C∩inside hd c z A B)∧z∈closure (C∩outside hd c z A B) := by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let C:=connectedComponentIn (F⁻¹' K) z
  let U:=inside hd c z A B
  let W:=outside hd c z A B
  let V:=inside hd c y ((d:ℝ)^t*A) R
  let T:=outside hd c y ((d:ℝ)^t*A) R
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 z):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 z):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hA'L:Tendsto (fun u=>physicalStrip hd c (u,(d:ℝ)^t*A)) (𝓝[>] 0) (𝓝 y):=by
    -- The first coordinate varies, but the degree exponent is the fixed outside t.
    simp only [physicalStrip_eq_angle_ray]
    exact hA'
  have hB'L:Tendsto (fun u=>physicalStrip hd c (u,R)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hB'
  obtain ⟨_,_,hUW,hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  obtain ⟨_,_,hVT,_,_,_⟩:=dynamical_ray_pair_two_components hd hc hR hR1 hA'L hB'L
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  obtain ⟨r,s,hr,hs,hFU,hFW⟩:=actual_regular_pair_forward_both_sides hd hc hAB hB1 hR hR1 hPhase hA hB hA' hB' hz hReg
  have hIso:=actual_compact_inverse_component_locally_isolated hd c t hK hConn (hz.symm ▸ hyK)
  obtain ⟨r0,hr0,hIs⟩:=Metric.mem_nhds_iff.1 hIso
  have hInv(m:ℕ)(w:ℂ)(hw:(criticalIter d c)^[m] w∈filledJuliaSet d c):w∈filledJuliaSet d c:=by
    induction m generalizing w with
    | zero=>simpa using hw
    | succ m ih=>
      rw [iterate_succ_apply] at hw
      rw [←preimage_filledJuliaSet hd c]
      exact ih _ hw
  have hCF:C⊆filledJuliaSet d c:=fun w hw=>hInv t w (hKF (show F w∈K from connectedComponentIn_subset (F ⁻¹' K) z hw))
  have hCut(w:ℂ)(hw:w∈C)(hne:w≠z):w∈U∪W:=by
    change U∪W=(actualClosedRay hd c A z∪actualClosedRay hd c B z)ᶜ at hCov
    rw [hCov]
    intro he
    have he':w∈filledJuliaSet d c∩(actualClosedRay hd c A z∪actualClosedRay hd c B z):=⟨hCF hw,he⟩
    rw [hLine.2] at he'
    exact hne (mem_singleton_iff.1 he')
  have hLift(O:Set ℂ)(hO:O∈𝓝 z)(J:Set ℂ)(hJ:y∈closure (K∩J))(hyJ:y∉J):
      ∃w∈O,w∈C∧F w∈J∧w∈ball z r∧w∈ball z s∧w≠z:=by
    obtain ⟨δ,hδ,hB⟩:=Metric.mem_nhds_iff.1 hO
    let P:=ball z δ∩ball z r∩ball z s∩ball z r0
    have hPo:IsOpen P:=((isOpen_ball.inter isOpen_ball).inter isOpen_ball).inter isOpen_ball
    have hzP:z∈P:=⟨⟨⟨mem_ball_self hδ,mem_ball_self hr⟩,mem_ball_self hs⟩,mem_ball_self hr0⟩
    have hY:y∈F '' P:=⟨z,hzP,hz⟩
    obtain ⟨v,⟨w,hw,he⟩,hv⟩:=mem_closure_iff_nhds.1 hJ _ ((iterate_isOpenMap hd c t _ hPo).mem_nhds hY)
    have hwC:w∈C:=hIs hw.2 (he.symm ▸ hv.1)
    have hFJ:F w∈J:=by
      change (criticalIter d c)^[t] w∈J
      rw [he]
      exact hv.2
    refine ⟨w,hB hw.1.1.1,hwC,hFJ,hw.1.1.2,hw.1.2,?_⟩
    intro e
    change (criticalIter d c)^[t] w∈J at hFJ
    rw [e,hz] at hFJ
    exact hyJ hFJ
  have hyCut:y∈actualClosedRay hd c ((d:ℝ)^t*A) y∪actualClosedRay hd c R y:=Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hyV:y∉V:=fun he=>connectedComponentIn_subset _ _ he hyCut
  have hyT:y∉T:=fun he=>connectedComponentIn_subset _ _ he hyCut
  constructor
  · apply mem_closure_iff_nhds.2
    intro O hO
    obtain ⟨w,hwO,hwC,hwV,hwr,hws,hwne⟩:=hLift O hO V hU hyV
    exact ⟨w,hwO,hwC,(hCut w hwC hwne).resolve_right (fun he=>disjoint_left.1 hVT hwV (hFW ⟨he,hws⟩))⟩
  · apply mem_closure_iff_nhds.2
    intro O hO
    obtain ⟨w,hwO,hwC,hwT,hwr,hws,hwne⟩:=hLift O hO T hW hyT
    exact ⟨w,hwO,hwC,(hCut w hwC hwne).resolve_left (fun he=>disjoint_left.1 hVT (hFU ⟨he,hwr⟩) hwT)⟩

/-- Exact companion for ANY preimage ray at the chosen true fine
island marked point. The source ray angle A is retained, and B is
an actual lift of an occupied companion at the true periodic target. -/
theorem actual_fine_island_landing_companion {d t p:ℕ}(hd:2≤d){c z y:ℂ}
    (hc:c∈RepellingInfinite d)(hPer:ExactPeriodicPoint d c y p)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)(hKF:K⊆filledJuliaSet d c)
    (hyK:y∈K)(hz:(criticalIter d c)^[t] z=y)
    (hNext:∀A∈landingAngles d hd c y,∃B:ℝ,A<B∧B<A+1∧B∈landingAngles d hd c y∧
      y∈closure (K∩inside hd c y A B)∧y∈closure (K∩outside hd c y A B))
    {A:ℝ}(hA:A∈landingAngles d hd c z) :
    let C:=connectedComponentIn (((criticalIter d c)^[t])⁻¹' K) z
    ∃ B:ℝ,A<B∧B<A+1∧B∈landingAngles d hd c z∧
      z∈closure (C∩inside hd c z A B)∧z∈closure (C∩outside hd c z A B) := by
  let D:ℝ:=(d:ℝ)^t
  have hNo:∀k:ℕ,criticalOrbit d c k≠y:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hPer.1
    (by simpa [orbitPoint] using hPer.periodic.2)
  have hReg:deriv ((criticalIter d c)^[t]) z≠0:=by
    apply iterate_deriv_ne_zero hd c t
    rw [hz]
    exact not_mem_criticalValueSet_iff.2 (fun k _ _=>(hNo k).symm)
  have hA':D*A∈landingAngles d hd c y:=by
    have h:=actual_shifted_angle_lands (k:=t) hd hc.1 hA
    rwa [hz] at h
  obtain ⟨R,hR,hR1,hR',hU,hW⟩:=hNext (D*A) hA'
  obtain ⟨B0,hB0,hBPh⟩:=iterate_preimage_of_landing_ray_exact_phase hd hc.1 hR' (show orbitPoint d c z t=y from hz)
  obtain ⟨k,hk,hk1⟩:=normalize_angle_interval A B0
  let B:=B0+(k:ℝ)
  have hB:B∈landingAngles d hd c z:=landingAngles_add_int hB0 k
  have hPhase:phaseAngle (D*B)=phaseAngle R:=by
    have he:phaseAngle (D*B)=(phaseAngle B)^(d^t):=by simpa [D,Nat.cast_pow] using phaseAngle_pow B (d^t)
    rw [he,show phaseAngle B=phaseAngle B0 from phaseAngle_add_int B0 k,hBPh]
  have hAB:A<B:=lt_of_le_of_ne hk (fun he=>phaseAngle_ne_of_strict_turn hR hR1
    (show phaseAngle (D*A)=phaseAngle R from (congrArg (fun x=>phaseAngle (D*x)) he).trans hPhase))
  exact ⟨B,hAB,hk1,hB,actual_fine_island_pair_two_sided hd hc.1 hK hConn hKF hyK hz hReg
    hAB hk1 hR hR1 hPhase hA hB hA' hR' hU hW⟩

/-- The exact hComp interface needed by actual complete finite paired
ordinary-cut construction at any finite-depth fine island. -/
theorem actual_fine_island_every_ray_companion {d t p:ℕ}(hd:2≤d){c z₀ y:ℂ}
    (hc:c∈RepellingInfinite d)(hPer:ExactPeriodicPoint d c y p)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)(hKF:K⊆filledJuliaSet d c)
    (hyK:y∈K)
    (hNext:∀A∈landingAngles d hd c y,∃B:ℝ,A<B∧B<A+1∧B∈landingAngles d hd c y∧
      y∈closure (K∩inside hd c y A B)∧y∈closure (K∩outside hd c y A B)) :
    let C:=connectedComponentIn (((criticalIter d c)^[t])⁻¹' K) z₀
    let M:={z∈C|((criticalIter d c)^[t]) z=y}
    ∀v∈actualRayLandingPairs hd c M,∃A B:ℝ,A<B∧B<A+1∧
      (v.1=stripExp (0,A)∨v.1=stripExp (0,B))∧
      Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 v.2)∧
      Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 v.2)∧
      (C∩inside hd c v.2 A B).Nonempty∧(C∩outside hd c v.2 A B).Nonempty := by
  let C:=connectedComponentIn (((criticalIter d c)^[t])⁻¹' K) z₀
  let M:={z∈C|((criticalIter d c)^[t]) z=y}
  change ∀v∈actualRayLandingPairs hd c M,∃A B:ℝ,A<B∧B<A+1∧
      (v.1=stripExp (0,A)∨v.1=stripExp (0,B))∧
      Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 v.2)∧
      Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 v.2)∧
      (C∩inside hd c v.2 A B).Nonempty∧(C∩outside hd c v.2 A B).Nonempty
  intro v hv
  obtain ⟨A,hA⟩:=exists_real_angle hv.1
  have hLand:A∈landingAngles d hd c v.2:=by
    change Tendsto (rayPt (fun (q : ℂ × ℂ) => globalChi d hd q.1 q.2) c (phaseAngle A)) (𝓝[>] 0) (𝓝 v.2)
    rw [hA]
    exact hv.2.2
  obtain ⟨B,hAB,hB1,hB,hU,hW⟩:=actual_fine_island_landing_companion hd hc hPer hK hConn hKF hyK hv.2.1.2 hNext hLand
  have hC:C=connectedComponentIn (((criticalIter d c)^[t])⁻¹' K) v.2:=connectedComponentIn_eq hv.2.1.1
  rw [←hC] at hU hW
  obtain ⟨u,hu,_⟩:=Metric.mem_closure_iff.1 hU 1 one_pos
  obtain ⟨w,hw,_⟩:=Metric.mem_closure_iff.1 hW 1 one_pos
  refine ⟨A,B,hAB,hB1,Or.inl ((strip_zero_phaseAngle A).trans hA).symm,?_,?_,⟨u,hu⟩,⟨w,hw⟩⟩
  · simp only [physicalStrip_eq_angle_ray];exact hLand
  · simp only [physicalStrip_eq_angle_ray];exact hB

/-- Completely actual Phase A input to the AL4.3 paired-cut system,
for EVERY finite pullback island of EVERY periodic flower, with
every actual ray at every marked inverse divider. -/
theorem actual_state_fine_island_every_ray_companion {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)(i:Fin p)(t:ℕ)(z₀:ℂ) :
    let b:=(criticalIter d c)^[i.val] N.y
    let K:=actualFlower Lnew i
    let C:=connectedComponentIn (((criticalIter d c)^[t])⁻¹' K) z₀
    let M:={z∈C|((criticalIter d c)^[t]) z=b}
    ∀v∈actualRayLandingPairs hd c M,∃A B:ℝ,A<B∧B<A+1∧
      (v.1=stripExp (0,A)∨v.1=stripExp (0,B))∧
      Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 v.2)∧
      Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 v.2)∧
      (C∩inside hd c v.2 A B).Nonempty∧(C∩outside hd c v.2 A B).Nonempty := by
  let f:=criticalIter d c
  let K:=actualFlower Lnew i
  let b:=f^[i.val] N.y
  obtain ⟨hNper,hY⟩:=actual_next_state_anchor hd hq hy Lold Lnew S N
  have hGeo:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G S N hSub i
  have hPer:ExactPeriodicPoint d c b p:=exact_periodic_shift hNper i.val
  have hKF:K⊆filledJuliaSet d c:=by
    apply hGeo.2.2.2.1.trans
    rintro z ⟨w,hw,rfl⟩
    have hwK:=littleCycle_subset_filled hy.1 Lold (mem_littleCycle.2 ⟨0,hy.1,w,hw,rfl⟩)
    have hInv:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=
      fun z hz=>by rwa [←preimage_filledJuliaSet hd c] at hz
    exact (hInv.iterate _) hwK
  obtain ⟨hNext,hPair⟩:=actual_state_whole_flower_companion hd hq hc hy Lold Lnew O G S N hSub i
  have hComp(A:ℝ)(hA:A∈landingAngles d hd c b):∃B:ℝ,A<B∧B<A+1∧B∈landingAngles d hd c b∧
      b∈closure (K∩inside hd c b A B)∧b∈closure (K∩outside hd c b A B):=by
    obtain ⟨B,hGap,hB1⟩:=hNext A hA
    exact ⟨B,hGap.2.2.1,hB1,hGap.2.1,hPair A B hGap.2.2.1 hB1 hA hGap.2.1⟩
  exact actual_fine_island_every_ray_companion hd hc hPer hGeo.1 hGeo.2.1 hKF hGeo.2.2.1 hComp

end GeneralMultibrot.ActualFineIslandCompanionPairs
