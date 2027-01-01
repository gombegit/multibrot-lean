/- Absolute physical no-return excludes the critical point from
every marked periodic star at a fixed finite depth; using the full
critical preimage, it also excludes the critical value from every
such star. This is the missing uniform star-escape mechanism for
arbitrary finite primitive/satellite prefixes. -/
module
public import GeneralMultibrot.ActualMultiStarSectorIncidence
public import GeneralMultibrot.FatouComponentCover
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualPuzzleClosureRay
open GeneralMultibrot.ActualLocalSectorForward GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualMultiStarGeometry
open GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.ActualMultiStarSectorIncidence
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualOldCriticalGate
namespace GeneralMultibrot.ActualMultiStarEscape
set_option maxHeartbeats 2500000

theorem multi_critical_orbit_mem_region {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈RepellingInfinite d)
    {R:ℝ}(hR:0<R)(n j:ℕ):criticalOrbit d c j∈multiRegion hd c Q R n:=by
  have hK:=criticalOrbit_in_filled_of_connected hd hc.1 j
  refine ⟨by change greenPotential d c (criticalOrbit d c j)<R/(d:ℝ)^n;rw [greenPotential_zero_of_mem_filled hd hK];positivity,?_⟩
  rintro ⟨u,hu,⟨t,ht,he⟩|hL⟩
  · exact ray_not_mem_filledJulia hd (globalChart d hd) hc.1 hu.1 ht (he.symm ▸ hK)
  · obtain ⟨hP,b,hb,_⟩:=hu.2
    have he:=image_ray_lands hd (globalChart d hd) hc.1 hu.1 n hL
    have hEq:orbitPoint d c (criticalOrbit d c j) n=b:=tendsto_nhds_unique he hb.2
    have hbP:=dividing_periodic_mark hd hQ hc.1 hP hb
    exact critical_orbit_cannot_meet_preperiodic hc (z:=criticalOrbit d c j) (m:=n) (n:=Q) hQ
      (by rw [hEq];exact hbP.2) j rfl

theorem multiPiece_antitone {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c x:ℂ}(hc:c∈RepellingInfinite d){R:ℝ}(hR:0<R):
    Antitone (fun n:ℕ=>multiPiece hd c Q R n x):=by
  apply antitone_nat_of_succ_le
  intro n
  exact connectedComponentIn_mono _ (actual_depth_puzzle_region_nested hd c (dividing_forward hd hQ hc) hR n)

theorem multiOrbit_step {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈RepellingInfinite d)
    {R:ℝ}(hR:0<R)(n j:ℕ):
    let U:=multiPiece hd c Q R (n+1) (criticalOrbit d c j)
    let V:=multiPiece hd c Q R n (criticalOrbit d c (j+1))
    criticalIter d c '' U=V∧(0∉U→BijOn (criticalIter d c) U V)∧(0∈U→U=criticalIter d c ⁻¹' V):=by
  have hL(u:ℂ)(hu:u∈dividingPhases d hd c Q):∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 z):=by
    obtain ⟨_,z,hz,_⟩:=hu
    exact ⟨z,hz.2⟩
  have h:=actual_puzzle_depth_component_step hd hc.1 (dividing_finite hd hQ c) hL hR n
    (multi_critical_orbit_mem_region hd hQ hc hR (n+1) j)
  simpa only [multiPiece,multiRegion,criticalOrbit_succ,criticalIter] using h

theorem multiOrbit_iterate_image {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈RepellingInfinite d){R:ℝ}(hR:0<R)(n k:ℕ):
    ∀j:ℕ,((criticalIter d c)^[k]) '' multiPiece hd c Q R (n+k) (criticalOrbit d c j)=
      multiPiece hd c Q R n (criticalOrbit d c (j+k)):=by
  induction k with
  | zero=>intro j;simp only [iterate_zero,image_id,Nat.add_zero]
  | succ k ih=>
    intro j
    rw [iterate_succ,image_comp,show n+k.succ=n+k+1 by omega,(multiOrbit_step hd hQ hc hR (n+k) j).1,ih (j+1)]
    rw [show j+1+k=j+k.succ by omega]

theorem multiPiece_subset_sector_of_point {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b u:ℂ}(hc:c∈RepellingInfinite d)
    (hu:u∈dividingPhases d hd c Q)(hb:u∈actualLandedPhases d hd c b){R:ℝ}(n:ℕ){x z:ℂ}
    {A B:ℝ}(hG:NextGap (landingAngles d hd c b) A B)
    (hz:z∈multiPiece hd c Q R n x)(hzS:z∈gapSector hd c b A B):
    multiPiece hd c Q R n x⊆gapSector hd c b A B:=by
  have hSub:multiPiece hd c Q R n x⊆(actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ:=by
    intro w hw h
    exact (connectedComponentIn_subset _ _ hw).2
      (periodic_star_cut_subset hd hQ hc hu hb n (union_subset (ray_sub_star hd hG.1) (ray_sub_star hd hG.2.1) h))
  rw [gapSector,connectedComponentIn_eq hzS]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hz hSub

theorem actual_critical_zero_outside_all_periodic_stars {d Q N:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}
    (hc:c∈RepellingInfinite d){R:ℝ}(hR:0<R)
    (hNo:∀i:ℕ,0 < i → criticalOrbit d c i∉multiPiece hd c Q R N 0)
    {b u:ℂ}(hu:u∈dividingPhases d hd c Q)(hb:u∈actualLandedPhases d hd c b):
    (0:ℂ)∉multiStar hd c Q R (N+Q) b:=by
  intro h0
  have hB:=dividing_periodic_mark hd hQ hc.1 hu.1 hb
  let p:=Function.minimalPeriod (criticalIter d c) b
  have hp:ExactPeriodicPoint d c b p:=periodicPoint_minimalPeriod hB
  have h0K:=criticalOrbit_in_filled_of_connected hd hc.1 0
  rw [criticalOrbit_zero] at h0K
  have h0Reg:=multi_critical_orbit_mem_region hd hQ hc hR (N+Q) 0
  rw [criticalOrbit_zero] at h0Reg
  have hxTouch:=multiStar_incident_piece_closure hd hQ hc hu hb hR (N+Q) h0K h0Reg h0
  have hFull:=dividing_is_full hd hQ hc hu hb
  obtain ⟨v,hv,w,hw,hvw⟩:=hFull.2
  obtain ⟨A,hA⟩:=exists_real_angle hv.1
  obtain ⟨B,hB'⟩:=exists_real_angle hw.1
  have hAL:A∈landingAngles d hd c b:=by
    change Tendsto (rayPt _ c (phaseAngle A)) _ (𝓝 b)
    rw [hA];exact hv.2
  have hBL:B∈landingAngles d hd c b:=by
    change Tendsto (rayPt _ c (phaseAngle B)) _ (𝓝 b)
    rw [hB'];exact hw.2
  have h0Off:(0:ℂ)∉star d hd c b:=by
    intro h
    exact h0Reg.2 (periodic_star_cut_subset hd hQ hc hu hb (N+Q) h)
  obtain ⟨P,W,hG,hW1,h0S⟩:=actual_point_inside_adjacent_star_sector hd hQ hc.1 hp
    (hc.2.1 b p hp.periodic) hAL hBL (by rw [hA,hB'];exact hvw)
    (by rw [hA];simpa using (hFull.1 hv).1.2) h0Off
  let S:=gapSector hd c b P W
  let U:=multiPiece hd c Q R (N+Q) 0
  let V:=multiPiece hd c Q R N 0
  let E:=multiPiece hd c Q R N (criticalOrbit d c Q)
  have h0U:0∈U:=mem_connectedComponentIn h0Reg
  have hUV:U⊆V:=multiPiece_antitone hd hQ hc hR (Nat.le_add_right _ _)
  have hVS:V⊆S:=multiPiece_subset_sector_of_point hd hQ hc hu hb N hG (hUV h0U) h0S
  obtain ⟨r,hr,hMap⟩:=actual_periodic_adjacent_sector_return hd hQ hc hu hb hG hW1
  obtain ⟨z,hzB,hzU⟩:=mem_closure_iff.1 hxTouch _ isOpen_ball (mem_ball_self hr)
  have hFzS:((criticalIter d c)^[Q]) z∈S:=hMap ⟨hVS (hUV hzU),hzB⟩
  have hImg:((criticalIter d c)^[Q]) '' U=E:=by
    simpa only [U,E,criticalOrbit_zero,Nat.zero_add] using multiOrbit_iterate_image hd hQ hc hR N Q 0
  have hzE:((criticalIter d c)^[Q]) z∈E:=by rw [←hImg];exact mem_image_of_mem _ hzU
  have hES:E⊆S:=multiPiece_subset_sector_of_point hd hQ hc hu hb N hG hzE hFzS
  have hbE:b∈closure E:=by
    have h:=image_closure_subset_closure_image (return_continuous d c Q)
      (mem_image_of_mem ((criticalIter d c)^[Q]) hxTouch)
    rwa [hImg,show ((criticalIter d c)^[Q]) b=b from hB.2] at h
  have hEq:V=E:=multiPiece_adjacent_unique hd hQ hc hu hb hR N hG hW1 (closure_mono hUV hxTouch) hbE hVS hES
  have hcE:criticalOrbit d c Q∈E:=mem_connectedComponentIn (multi_critical_orbit_mem_region hd hQ hc hR N Q)
  apply hNo Q hQ
  change criticalOrbit d c Q∈V
  rw [hEq]
  exact hcE

theorem actual_critical_value_outside_all_periodic_stars {d Q N:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}
    (hc:c∈RepellingInfinite d){R:ℝ}(hR:0<R)
    (hNo:∀i:ℕ,0 < i → criticalOrbit d c i∉multiPiece hd c Q R N 0)
    {b u:ℂ}(hu:u∈dividingPhases d hd c Q)(hb:u∈actualLandedPhases d hd c b):
    c∉multiStar hd c Q R (N+Q) b:=by
  intro hC
  let n:=N+Q
  let V:=multiPiece hd c Q R n c
  let U:=multiPiece hd c Q R (n+1) 0
  have hC1:criticalOrbit d c 1=c:=criticalOrbit_one_of_pos (by omega:0<d) c
  have h0Reg:=multi_critical_orbit_mem_region hd hQ hc hR (n+1) 0
  rw [criticalOrbit_zero] at h0Reg
  have hCReg:=multi_critical_orbit_mem_region hd hQ hc hR n 1
  rw [hC1] at hCReg
  have hCK:=criticalOrbit_in_filled_of_connected hd hc.1 1
  rw [hC1] at hCK
  have hbCl:=multiStar_incident_piece_closure hd hQ hc hu hb hR n hCK hCReg hC
  have hStep:=multiOrbit_step hd hQ hc hR n 0
  rw [criticalOrbit_zero,show 0+1=1 by omega,hC1] at hStep
  have hPre:U=criticalIter d c ⁻¹' V:=hStep.2.2 (mem_connectedComponentIn h0Reg)
  let y:=orbitPoint d c b (Q-1)
  let v:=u^(d^(Q-1))
  have hPy:v∈dividingPhases d hd c Q:=by
    change u^(d^(Q-1))∈dividingPhases d hd c Q
    induction Q-1 with
    | zero=>simpa using hu
    | succ k ih=>rw [pow_succ,pow_mul];exact dividing_forward hd hQ hc ih
  have hyLand:v∈actualLandedPhases d hd c y:=⟨by simp [v,norm_pow,hb.1],image_ray_lands hd (globalChart d hd) hc.1 hb.1 (Q-1) hb.2⟩
  have hyv:criticalIter d c y=b:=by
    dsimp [y,orbitPoint]
    rw [(iterate_succ_apply' (criticalIter d c) (Q-1) b).symm,show (Q-1).succ=Q by omega]
    exact (dividing_periodic_mark hd hQ hc.1 hu.1 hb).2
  have hyU:y∈closure U:=by
    rw [hPre,←(criticalIter_isOpenMap hd c).preimage_closure_eq_closure_preimage
      (show Continuous (criticalIter d c) from by simpa only [iterate_one] using return_continuous d c 1)]
    change criticalIter d c y∈closure V
    rw [hyv];exact hbCl
  have h0Star:0∈multiStar hd c Q R (n+1) y:=
    multiStar_contains_incident_piece hd hQ hc (dividing_periodic_mark hd hQ hc.1 hPy.1 hyLand) hR (n+1) hyU
      (mem_connectedComponentIn h0Reg)
  have h0':0∈multiStar hd c Q R n y:=multiStar_antitone hd hQ hc hR (Nat.le_succ n) h0Star
  exact actual_critical_zero_outside_all_periodic_stars hd hQ hc hR hNo hPy hyLand h0'

end GeneralMultibrot.ActualMultiStarEscape
