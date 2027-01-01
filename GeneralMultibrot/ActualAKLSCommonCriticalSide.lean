/- Common actual numerical phases at every depth locate each model
critical orbit on the same ORIENTED side of every corresponding pair.
A third genuine marked vertex distinguishes the side labels.  Use
the already verified intrinsic same-side theorem, so no presumed
orientation of a hybrid chart is needed here. -/
module
public import GeneralMultibrot.ActualAKLSOrientedHybridSides
public import GeneralMultibrot.ActualPairedRelativePuzzleComponents
public import GeneralMultibrot.ActualAKLSRelativeCircleOrder

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualAKLSRelativeCircleOrder
open GeneralMultibrot.ActualAKLSOrientedHybridSides GeneralMultibrot.ActualIntrinsicSameSide
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualPairedRelativePuzzleComponents
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer
namespace GeneralMultibrot.ActualAKLSCommonCriticalSide
set_option maxHeartbeats 4800000

theorem actual_third_landing_gap_iff_angle {d:ℕ}(hd:2≤d){c b z:ℂ}
    (hc:c∈multibrotSet d)(hz:z∈filledJuliaSet d c)(hne:z≠b)
    {A B T:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c b)(hB:B∈landingAngles d hd c b)
    (hT:T∈landingAngles d hd c z)(hTurn:T∈Ioo A (A+1))(hTB:T≠B):
    z∈gapSector hd c b A B↔T∈Ioo A B:=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 b):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A)) (𝓝[>]0) (𝓝 b) at hA
    simpa only [physicalStrip_eq_angle_ray] using hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 b):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle B)) (𝓝[>]0) (𝓝 b) at hB
    simpa only [physicalStrip_eq_angle_ray] using hB
  have hTL:Tendsto (fun t=>physicalStrip hd c (t,T)) (𝓝[>]0) (𝓝 z):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle T)) (𝓝[>]0) (𝓝 z) at hT
    simpa only [physicalStrip_eq_angle_ray] using hT
  have h:=actual_third_landing_inside_oriented_gap hd hc hz hne hAB hB1 hAL hBL hTL
  refine ⟨?_,h.1⟩
  intro hzS
  by_contra hn
  have he:B<T:=lt_of_le_of_ne (le_of_not_gt (fun ht=>hn ⟨hTurn.1,ht⟩)) hTB.symm
  have hzW:=h.2 ⟨he,hTurn.2⟩
  rw [opposite_sector_compl_closure hd hc hAB hB1 hA hB] at hzW
  exact hzW (subset_closure hzS)

/-- Chosen genuine common marked points, including one at a distinct
vertex, identify actual corresponding side memberships of every
normalized model critical orbit point. -/
theorem actual_aligned_critical_pair_side {d n q m:ℕ}(hd:2≤d)(hq:0<q)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b n}{Ca:ModelChart S.base.left}{Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m)
    (hPer:∀u∈actualLandedPhases d hd a x,u^(d^(n*q))=u)
    (hAligned:∀i:M.X,M.qa i=M.qb i)
    {i j k:M.X}(hij:i≠j)(hStar:M.za i=M.za j)(hk:M.za k≠M.za i)
    {P Q:ℝ}(hPQ:P<Q)(hQ1:Q<P+1)(hPi:phaseAngle P=M.qa i)(hQj:phaseAngle Q=M.qa j)
    (r:ℕ):
    criticalOrbit d Ca.a r∈gapSector hd Ca.a (Ca.J (M.za i)) P Q↔
      criticalOrbit d Cb.a r∈gapSector hd Cb.a (Cb.J (M.zb i)) P Q:=by
  have hStarB:M.zb i=M.zb j:=(M.stars i j).1 hStar
  have hkB:M.zb k≠M.zb i:=fun he=>hk ((M.stars k i).2 he)
  have hki:k≠i:=fun he=>hk (congrArg M.za he)
  have hkj:k≠j:=fun he=>hk ((congrArg M.za he).trans hStar.symm)
  have hU(i:M.X):(i:ℂ)∈eventualPhaseSet d (n*m) (n*q):=by
    have he:(i:ℂ)∈physicalFullPulledPhases S.base.left m x:=M.Xleft ▸ i.2
    obtain ⟨u,hu,hwN,hwP,_⟩:=mem_iUnion₂.1 he
    exact ⟨hwN,by rw [hwP,hPer u hu]⟩
  obtain ⟨A,B,hAB,hB1,hAi,hBj⟩:=distinct_phases_ordered_angles (M.unit i) (M.unit j)
    (fun he=>hij (Subtype.ext he))
  obtain ⟨T,hTurn,hTk⟩:=actual_angle_in_one_turn (M.unit k) A
  have hTA:A<T:=lt_of_le_of_ne hTurn.1 (fun he=>hki (Subtype.ext (hTk.symm.trans ((congrArg phaseAngle he.symm).trans hAi))))
  have hTB:T≠B:=fun he=>hkj (Subtype.ext (hTk.symm.trans ((congrArg phaseAngle he).trans hBj)))
  obtain ⟨V,hVTurn,hVk⟩:=actual_angle_in_one_turn (M.qaUnit k) P
  have hVP:P<V:=lt_of_le_of_ne hVTurn.1 (fun he=>hki (M.qaInj
    (hVk.symm.trans ((congrArg phaseAngle he.symm).trans hPi))))
  have hVQ:V≠Q:=fun he=>hkj (M.qaInj (hVk.symm.trans ((congrArg phaseAngle he).trans hQj)))
  have hA:A∈landingAngles d hd a (M.za i):=by
    change Tendsto (rayPt _ a (phaseAngle A)) _ _
    rw [hAi];exact M.zaLand i
  have hB:B∈landingAngles d hd a (M.za i):=by
    change Tendsto (rayPt _ a (phaseAngle B)) _ _
    rw [hBj,hStar];exact M.zaLand j
  have hA':A∈landingAngles d hd b (M.zb i):=by
    change Tendsto (rayPt _ b (phaseAngle A)) _ _
    rw [hAi];exact M.zbLand i
  have hB':B∈landingAngles d hd b (M.zb i):=by
    change Tendsto (rayPt _ b (phaseAngle B)) _ _
    rw [hBj,hStarB];exact M.zbLand j
  have hT:T∈landingAngles d hd a (M.za k):=by
    change Tendsto (rayPt _ a (phaseAngle T)) _ _
    rw [hTk];exact M.zaLand k
  have hT':T∈landingAngles d hd b (M.zb k):=by
    change Tendsto (rayPt _ b (phaseAngle T)) _ _
    rw [hTk];exact M.zbLand k
  have hP:P∈landingAngles d hd Ca.a (Ca.J (M.za i)):=by
    change Tendsto (rayPt _ Ca.a (phaseAngle P)) _ _
    rw [hPi];exact M.qaLand i
  have hQ:Q∈landingAngles d hd Ca.a (Ca.J (M.za i)):=by
    change Tendsto (rayPt _ Ca.a (phaseAngle Q)) _ _
    rw [hQj,hStar];exact M.qaLand j
  have hP':P∈landingAngles d hd Cb.a (Cb.J (M.zb i)):=by
    change Tendsto (rayPt _ Cb.a (phaseAngle P)) _ _
    rw [hPi,hAligned];exact M.qbLand i
  have hQ':Q∈landingAngles d hd Cb.a (Cb.J (M.zb i)):=by
    change Tendsto (rayPt _ Cb.a (phaseAngle Q)) _ _
    rw [hQj,hAligned,hStarB];exact M.qbLand j
  have hV:V∈landingAngles d hd Ca.a (Ca.J (M.za k)):=by
    change Tendsto (rayPt _ Ca.a (phaseAngle V)) _ _
    rw [hVk];exact M.qaLand k
  have hV':V∈landingAngles d hd Cb.a (Cb.J (M.zb k)):=by
    change Tendsto (rayPt _ Cb.a (phaseAngle V)) _ _
    rw [hVk,hAligned];exact M.qbLand k
  have hAP:Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (physicalStrip hd a (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle P)):=by
    simp only [physicalStrip_eq_angle_ray,hAi,hPi];exact M.qaLim i
  have hBQ:Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (physicalStrip hd a (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle Q)):=by
    simp only [physicalStrip_eq_angle_ray,hBj,hQj];exact M.qaLim j
  have hAP':Tendsto (fun t=>globalPhi d hd Cb.a (Cb.J (physicalStrip hd b (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle P)):=by
    simp only [physicalStrip_eq_angle_ray,hAi,hPi,hAligned];exact M.qbLim i
  have hBQ':Tendsto (fun t=>globalPhi d hd Cb.a (Cb.J (physicalStrip hd b (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle Q)):=by
    simp only [physicalStrip_eq_angle_ray,hBj,hQj,hAligned];exact M.qbLim j
  let fa:=((criticalIter d a)^[n])^[r] 0
  let fb:=((criticalIter d b)^[n])^[r] 0
  have hfaK:fa∈littleFill S.base.left.L:=
    (show MapsTo ((criticalIter d a)^[n]) (littleFill S.base.left.L) (littleFill S.base.left.L)
      from fun z hz=>littleFill_return_invariant S.base.left.L hz).iterate r S.base.left.h0
  have hfbK:fb∈littleFill S.base.right.L:=
    (show MapsTo ((criticalIter d b)^[n]) (littleFill S.base.right.L) (littleFill S.base.right.L)
      from fun z hz=>littleFill_return_invariant S.base.right.L hz).iterate r S.base.right.h0
  have hfaNe:fa≠M.za i:=by simpa only [fa,←iterate_mul,criticalOrbit] using M.awayA i (n*r)
  have hfbNe:fb≠M.zb i:=by simpa only [fb,←iterate_mul,criticalOrbit] using M.awayB i (n*r)
  have hAmodel:=actual_intrinsic_same_side_iff hd S.base.hn ha S.base.left Ca
    (M.zaK i) hfaK (M.zaK k) hfaNe hk hAB hB1 hPQ hQ1 hA hB hP hQ hAP hBQ
  have hBmodel:=actual_intrinsic_same_side_iff hd S.base.hn hb S.base.right Cb
    (M.zbK i) hfbK (M.zbK k) hfbNe hkB hAB hB1 hPQ hQ1 hA' hB' hP' hQ' hAP' hBQ'
  have hAphase:phaseAngle A∈eventualPhaseSet d (n*m) (n*q):=hAi.symm ▸ hU i
  have hBphase:phaseAngle B∈eventualPhaseSet d (n*m) (n*q):=hBj.symm ▸ hU j
  have hSide:fa∈gapSector hd a (M.za i) A B↔fb∈gapSector hd b (M.zb i) A B:=
    actual_shared_ray_pair_returnOrbit_side hd (Nat.mul_pos S.base.hn hq) ha hb hCut
      hAB hB1 hA hB hA' hB' hAphase hBphase n r
  have hThirdA:=actual_third_landing_gap_iff_angle hd ha.1
    (tracked_fill_subset_global S.base.hn S.base.left (M.zaK k)) hk hAB hB1 hA hB hT ⟨hTA,hTurn.2⟩ hTB
  have hThirdB:=actual_third_landing_gap_iff_angle hd hb.1
    (tracked_fill_subset_global S.base.hn S.base.right (M.zbK k)) hkB hAB hB1 hA' hB' hT' ⟨hTA,hTurn.2⟩ hTB
  have hKV₁:littleFill S.base.left.L⊆S.base.left.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
  have hKV₂:littleFill S.base.right.L⊆S.base.right.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.right.L.closureIn)
  have hkCa:Ca.J (M.za k)≠Ca.J (M.za i):=fun he=>hk (Ca.Ji (hKV₁ (M.zaK k)) (hKV₁ (M.zaK i)) he)
  have hkCb:Cb.J (M.zb k)≠Cb.J (M.zb i):=fun he=>hkB (Cb.Ji (hKV₂ (M.zbK k)) (hKV₂ (M.zbK i)) he)
  have hThirdCa:=actual_third_landing_gap_iff_angle hd Ca.ha.1
    (Ca.Img ▸ mem_image_of_mem Ca.J (M.zaK k)) hkCa hPQ hQ1 hP hQ hV ⟨hVP,hVTurn.2⟩ hVQ
  have hThirdCb:=actual_third_landing_gap_iff_angle hd Cb.ha.1
    (Cb.Img ▸ mem_image_of_mem Cb.J (M.zbK k)) hkCb hPQ hQ1 hP' hQ' hV' ⟨hVP,hVTurn.2⟩ hVQ
  have hJfa:Ca.J fa=criticalOrbit d Ca.a r:=actual_chart_critical_orbit S.base.left Ca r
  have hJfb:Cb.J fb=criticalOrbit d Cb.a r:=actual_chart_critical_orbit S.base.right Cb r
  rw [hJfa] at hAmodel
  rw [hJfb] at hBmodel
  tauto

end GeneralMultibrot.ActualAKLSCommonCriticalSide
