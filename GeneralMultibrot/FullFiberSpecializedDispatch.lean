/-
Boundary rigidity for the canonical rational ray pair relation.

The proof follows the local connectivity argument in gombegit/multibrot-lean
at d6ba5c29f938a60ec77c20205be10fa5ef6a473f, with new namespaces and a
weaker separation hypothesis. FullFiberSpecializedLeaves provides the
arguments that use that hypothesis directly. The final theorem is
BoundaryRigidity.actual_boundary_repelling_pair_rigidity.
The base license and third-party attribution apply.
-/
module
public import GeneralMultibrot.FullFiberSpecializedLeaves
public import GeneralMultibrot.ActualGeneralMultibrotLocalConnectedDirect
@[expose] public section
noncomputable section

namespace GeneralMultibrot.FullFiberSpecialized.ActualCommonRayPairOrbitTransfer
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualPuzzleHeightIndependence
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.ActualMarkedEndpointPuzzleItinerary GeneralMultibrot.ActualFiniteCutCriticalItinerary
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.RayPullbackLanding GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2900000

/- Exact original declaration: GeneralMultibrot.ActualCommonRayPairOrbitTransfer.actual_shared_ray_pair_criticalOrbit_side -/
theorem actual_shared_ray_pair_criticalOrbit_side {d m n:ℕ} (hd:2≤d) (hn:0<n)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d m n) (hB:phaseAngle B∈eventualPhaseSet d m n) (j:ℕ):
    criticalOrbit d a j∈gapSector hd a x A B↔criticalOrbit d b j∈gapSector hd b y A B:=by
  let u:=pairPhases A B
  let s:=phaseAngle ((A+B)/2)
  have hI:Injective u:=pairPhases_injective (phaseAngle_ne_of_strict_turn hAB hB1)
  have hu(i:Fin 2):u i∈eventualPhaseSet d m n:=by
    rcases fin_two_cases i with rfl|rfl
    · simpa [u,pairPhases] using hA
    · simpa [u,pairPhases] using hB
  have hSu(i:Fin 2):s≠u i:=by
    rcases fin_two_cases i with rfl|rfl
    · exact (phaseAngle_ne_of_strict_turn (by linarith: A<(A+B)/2) (by linarith: (A+B)/2<A+1)).symm
    · exact phaseAngle_ne_of_strict_turn (by linarith: (A+B)/2<B) (by linarith: B<(A+B)/2+1)
  have h:=GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutCriticalItinerary.actual_critical_piece_position_of_indistinguishable (j:=j) hd hn hu hI (norm_phaseAngle _) hSu ha hb hCut
  have heA:=actual_two_ray_canonical_piece_eq_sector hd ha.1 hAB hB1 hAa hBa
  have heB:=actual_two_ray_canonical_piece_eq_sector hd hb.1 hAB hB1 hAb hBb
  change criticalOrbit d a j∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) (pairPhases A B) (phaseAngle ((A+B)/2)) a↔
    criticalOrbit d b j∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) (pairPhases A B) (phaseAngle ((A+B)/2)) b at h
  rw [heA,heB] at h
  have haK:criticalOrbit d a j∈filledJuliaSet d a:=criticalOrbit_in_filled_of_connected hd ha.1 j
  have hbK:criticalOrbit d b j∈filledJuliaSet d b:=criticalOrbit_in_filled_of_connected hd hb.1 j
  exact ⟨fun haS=>(h.1 ⟨haS,by change greenPotential d a (criticalOrbit d a j)<1;rw [greenPotential_zero_of_mem_filled hd haK];norm_num⟩).1,
    fun hbS=>(h.2 ⟨hbS,by change greenPotential d b (criticalOrbit d b j)<1;rw [greenPotential_zero_of_mem_filled hd hbK];norm_num⟩).1⟩

end GeneralMultibrot.FullFiberSpecialized.ActualCommonRayPairOrbitTransfer

namespace GeneralMultibrot.FullFiberSpecialized.ActualCommonRayPairOrbitTransfer
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualPuzzleHeightIndependence
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.ActualMarkedEndpointPuzzleItinerary GeneralMultibrot.ActualFiniteCutCriticalItinerary
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.RayPullbackLanding GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2900000

/- Exact original declaration: GeneralMultibrot.ActualCommonRayPairOrbitTransfer.actual_shared_ray_pair_returnOrbit_side -/
theorem actual_shared_ray_pair_returnOrbit_side {d m n:ℕ} (hd:2≤d) (hn:0<n)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d m n) (hB:phaseAngle B∈eventualPhaseSet d m n) (p j:ℕ):
    ((criticalIter d a)^[p])^[j] 0∈gapSector hd a x A B ↔
    ((criticalIter d b)^[p])^[j] 0∈gapSector hd b y A B:=by
  simpa only [criticalOrbit,iterate_mul] using
    GeneralMultibrot.FullFiberSpecialized.ActualCommonRayPairOrbitTransfer.actual_shared_ray_pair_criticalOrbit_side hd hn ha hb hCut hAB hB1 hAa hBa hAb hBb hA hB (p*j)

end GeneralMultibrot.FullFiberSpecialized.ActualCommonRayPairOrbitTransfer

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSCommonCriticalSide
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
open GeneralMultibrot.ActualAKLSCommonCriticalSide
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4800000

/- Exact original declaration: GeneralMultibrot.ActualAKLSCommonCriticalSide.actual_aligned_critical_pair_side -/
theorem actual_aligned_critical_pair_side {d n q m:ℕ}(hd:2≤d)(hq:0<q)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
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
    GeneralMultibrot.FullFiberSpecialized.ActualCommonRayPairOrbitTransfer.actual_shared_ray_pair_returnOrbit_side hd (Nat.mul_pos S.base.hn hq) ha hb hCut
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

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSCommonCriticalSide

namespace GeneralMultibrot.FullFiberSpecialized.ActualPairedRelativePuzzleMarking
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualFiniteCutRationalLamination GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualExactPreimageRayPhase GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPairedRelativePuzzleMarking
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualPairedRelativePuzzleMarking.actual_complete_relative_puzzle_marking -/
theorem actual_complete_relative_puzzle_marking {d n q:ℕ} (hd:2≤d) (hq:0<q)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (S:StrongPairedReturn d hd a b n) (Ca:ModelChart S.base.left) (Cb:ModelChart S.base.right)
    (hx:x∈littleFill S.base.left.L) (hy:y∈littleFill S.base.right.L)
    (hxP:ExactPeriodicPoint d a x n) (hyP:ExactPeriodicPoint d b y n)
    (hΘ:actualLandedPhases d hd a x=actualLandedPhases d hd b y)
    (hPer:∀u∈actualLandedPhases d hd a x,u^(d^(n*q))=u)
    (hTwo:∃u∈actualLandedPhases d hd a x,∃v∈actualLandedPhases d hd a x,u≠v)
    (H0a H0b:ℂ→ℂ)
    (hBijA:BijOn H0a (actualLandedPhases d hd a x) (actualLandedPhases d hd Ca.a (Ca.J x)))
    (hBijB:BijOn H0b (actualLandedPhases d hd b y) (actualLandedPhases d hd Cb.a (Cb.J y)))
    (hLimA:∀u∈actualLandedPhases d hd a x,
      Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (rayPt (fun p=>globalChi d hd p.1 p.2) a u t))) (𝓝[>] 0) (𝓝 (H0a u)))
    (hLimB:∀u∈actualLandedPhases d hd b y,
      Tendsto (fun t=>globalPhi d hd Cb.a (Cb.J (rayPt (fun p=>globalChi d hd p.1 p.2) b u t))) (𝓝[>] 0) (𝓝 (H0b u)))
    (m:ℕ):Nonempty (PairedPuzzleMarking S Ca Cb x y m):=by
  classical
  let X:=physicalFullPulledPhases S.base.left m x
  have hXeq:X=physicalFullPulledPhases S.base.right m y:=actual_common_full_pulled_physical_phases hd hq ha hb S hxP hyP hΘ hPer m
  have hFin:X.Finite:=actual_physicalFullPulledPhases_finite S.base.hn hq S.base.left hPer m
  obtain ⟨Ha,hHa,hLA⟩:=actual_full_lift_labeling hd S.base.hn hq ha S.base.left Ca hx hxP H0a hBijA hPer hLimA m
  obtain ⟨Hb,hHb,hLB⟩:=actual_full_lift_labeling hd S.base.hn hq hb S.base.right Cb hy hyP H0b hBijB
    (fun u hu=>hPer u (hΘ.symm ▸ hu)) hLimB m
  have hExistA(i:X):∃z∈littleFill S.base.left.L,((criticalIter d a)^[n])^[m] z=x∧
    Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a i) (𝓝[>] 0) (𝓝 z):=by
    obtain ⟨u,hu,hN,hP,z,hz,hZ,hL⟩:=mem_iUnion₂.1 i.2
    exact ⟨z,hz,hZ,hL⟩
  have hExistB(i:X):∃z∈littleFill S.base.right.L,((criticalIter d b)^[n])^[m] z=y∧
    Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b i) (𝓝[>] 0) (𝓝 z):=by
    have he:(i:ℂ)∈physicalFullPulledPhases S.base.right m y:=hXeq ▸ i.2
    obtain ⟨u,hu,hN,hP,z,hz,hZ,hL⟩:=mem_iUnion₂.1 he
    exact ⟨z,hz,hZ,hL⟩
  choose za hzaK hzaR hzaL using hExistA
  choose zb hzbK hzbR hzbL using hExistB
  let qa(i:X):ℂ:=Ha i
  let qb(i:X):ℂ:=Hb i
  have hHb':BijOn Hb X (pulledPhases d m (actualLandedPhases d hd Cb.a (Cb.J y))):=hXeq.symm ▸ hHb
  have hU(i:X):(i:ℂ)∈eventualPhaseSet d (n*m) (n*q):=by
    obtain ⟨u,hu,hwN,hwP,_⟩:=mem_iUnion₂.1 i.2
    exact ⟨hwN,by rw [hwP,hPer u hu]⟩
  have hStars(i j:X):za i=za j↔zb i=zb j:=by
    have he:=GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd (Nat.mul_pos S.base.hn hq) (hU i) (hU j) ha hb hCut
    constructor
    · intro h
      obtain ⟨w,h1,h2⟩:=he.1 ⟨za i,hzaL i,h.symm ▸ hzaL j⟩
      exact (tendsto_nhds_unique (hzbL i) h1).trans (tendsto_nhds_unique h2 (hzbL j))
    · intro h
      obtain ⟨w,h1,h2⟩:=he.2 ⟨zb i,hzbL i,h.symm ▸ hzbL j⟩
      exact (tendsto_nhds_unique (hzaL i) h1).trans (tendsto_nhds_unique h2 (hzaL j))
  have hTwo'(i:X):∃j:X,j≠i∧za j=za i:=by
    obtain ⟨u,hu,v,hv,hne⟩:=hTwo
    have hPick:∃t∈actualLandedPhases d hd a x,t≠(i:ℂ)^(d^(n*m)):=by
      by_cases he:u=(i:ℂ)^(d^(n*m))
      · exact ⟨v,hv,by rw [←he];exact hne.symm⟩
      · exact ⟨u,hu,he⟩
    obtain ⟨t,ht,htN⟩:=hPick
    obtain ⟨θ,hθ⟩:=exists_real_angle ht.1
    have hθL:θ∈landingAngles d hd a x:=by
      change Tendsto (rayPt _ a (phaseAngle θ)) _ _
      rw [hθ];exact ht.2
    have hZa:orbitPoint d a (za i) (n*m)=x:=by rw [orbitPoint,iterate_mul];exact hzaR i
    obtain ⟨η,hη,hηP⟩:=iterate_preimage_of_landing_ray_exact_phase hd ha.1 hθL hZa
    have hηX:phaseAngle η∈X:=mem_iUnion₂.2 ⟨t,ht,norm_phaseAngle η,hηP.trans hθ,za i,hzaK i,hzaR i,hη⟩
    let j:X:=⟨phaseAngle η,hηX⟩
    have hNe:j≠i:=by
      intro he
      exact htN ((congrArg (fun v:ℂ=>v^(d^(n*m))) (congrArg Subtype.val he)).symm.trans (hηP.trans hθ) |>.symm)
    exact ⟨j,hNe,tendsto_nhds_unique (hzaL j) hη⟩
  have hAx(i:X):∀k:ℕ,criticalOrbit d a k≠za i:=by
    have hz:orbitPoint d a (za i) (n*m)=x:=by rw [orbitPoint,iterate_mul];exact hzaR i
    exact critical_orbit_cannot_meet_preperiodic ha S.base.hn (by rw [hz];exact hxP.periodic.2)
  have hBx(i:X):∀k:ℕ,criticalOrbit d b k≠zb i:=by
    have hz:orbitPoint d b (zb i) (n*m)=y:=by rw [orbitPoint,iterate_mul];exact hzbR i
    exact critical_orbit_cannot_meet_preperiodic hb S.base.hn (by rw [hz];exact hyP.periodic.2)
  refine ⟨⟨X,hFin,rfl,hXeq,za,zb,qa,qb,fun i=>(hU i).1,fun i=>(hHa.mapsTo i.2).1,fun i=>(hHb'.mapsTo i.2).1,
    (fun i j h=>Subtype.ext (hHa.injOn i.2 j.2 h)),(fun i j h=>Subtype.ext (hHb'.injOn i.2 j.2 h)),
    ?_,?_,hzaK,hzbK,hzaR,hzbR,hzaL,hzbL,
    (fun i=>(hLA i i.2).2.2 (za i) (hzaK i) (hzaR i) (hzaL i)),
    (fun i=>(hLB i (hXeq ▸ i.2)).2.2 (zb i) (hzbK i) (hzbR i) (hzbL i)),
    (fun i=>(hLA i i.2).2.1),(fun i=>(hLB i (hXeq ▸ i.2)).2.1),hStars,hTwo',hAx,hBx⟩⟩
  · have e:range qa=Ha '' X:=by
      ext p
      constructor
      · rintro ⟨i,rfl⟩
        exact mem_image_of_mem Ha i.2
      · rintro ⟨w,hw,rfl⟩
        exact ⟨⟨w,hw⟩,rfl⟩
    exact e.trans hHa.image_eq
  · have e:range qb=Hb '' X:=by
      ext p
      constructor
      · rintro ⟨i,rfl⟩
        exact mem_image_of_mem Hb i.2
      · rintro ⟨w,hw,rfl⟩
        exact ⟨⟨w,hw⟩,rfl⟩
    exact e.trans hHb'.image_eq

end GeneralMultibrot.FullFiberSpecialized.ActualPairedRelativePuzzleMarking

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSFiniteWeakBundle
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ExteriorCovering GeneralMultibrot.JuliaConnectivity
open GeneralMultibrot.ActualAnchoredFinitePairCuts GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualAKLSMarkedPuzzleMap GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualAKLSVariableCompactGraph
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterPuzzleNest
open GeneralMultibrot.ActualParameterPulledMotion GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualAKLSCommonBaseWake GeneralMultibrot.ActualAKLSMotionAnalyticQC
open GeneralMultibrot.ActualAKLSAlignedSharedCharts GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualPairedRelativePuzzleMarking
open GeneralMultibrot.ActualPairedRelativePuzzleComponents GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualAKLSAlignedSharedCharts GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSMarkedDistinctVertex GeneralMultibrot.ActualAKLSCommonCriticalSide
open GeneralMultibrot.ActualAKLSMarkedSectorMap GeneralMultibrot.ActualAKLSVariableCompactGraph
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualAKLSMarkedPuzzleMap GeneralMultibrot.ActualAKLSCompactPointMotion
open GeneralMultibrot.ActualAKLSVariableCompactGraph
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3200000
set_option maxHeartbeats 3500000
set_option maxHeartbeats 5000000

/- Exact original declaration: GeneralMultibrot.ActualAKLSVariableCompactGraph.actual_get_complete_marking -/
lemma actual_get_complete_marking {d n:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(m:ℕ):
    Nonempty (PairedPuzzleMarking S C.Ca C.Cb C.x C.y m):=
  GeneralMultibrot.FullFiberSpecialized.ActualPairedRelativePuzzleMarking.actual_complete_relative_puzzle_marking hd (by have := C.hq;omega) ha hb hCut S C.Ca C.Cb
    C.hxK C.hyK C.hxP C.hyP C.hΘ C.hPer C.hTwo C.Ha C.Hb C.hBijA C.hBijB C.hLimA C.hLimB m

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSFiniteWeakBundle

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSFiniteWeakBundle
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ExteriorCovering GeneralMultibrot.JuliaConnectivity
open GeneralMultibrot.ActualAnchoredFinitePairCuts GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualAKLSMarkedPuzzleMap GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualAKLSVariableCompactGraph
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterPuzzleNest
open GeneralMultibrot.ActualParameterPulledMotion GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualAKLSCommonBaseWake GeneralMultibrot.ActualAKLSMotionAnalyticQC
open GeneralMultibrot.ActualAKLSAlignedSharedCharts GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualPairedRelativePuzzleMarking
open GeneralMultibrot.ActualPairedRelativePuzzleComponents GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualAKLSAlignedSharedCharts GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSMarkedDistinctVertex GeneralMultibrot.ActualAKLSCommonCriticalSide
open GeneralMultibrot.ActualAKLSMarkedSectorMap GeneralMultibrot.ActualAKLSVariableCompactGraph
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualAKLSMarkedPuzzleMap GeneralMultibrot.ActualAKLSCompactPointMotion
open GeneralMultibrot.ActualAKLSVariableCompactGraph
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3200000
set_option maxHeartbeats 3500000
set_option maxHeartbeats 5000000

/- Exact original declaration: GeneralMultibrot.ActualAKLSVariableCompactGraph.actual_common_marking_pair_side_any_depth -/
theorem actual_common_marking_pair_side_any_depth {d n m:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(F:PhaseFamily C)
    (hAligned:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→F.Ha m w=F.Hb m w)
    (M:PairedPuzzleMarking S C.Ca C.Cb C.x C.y m)
    {i j:M.X}(hij:i≠j)(hStar:M.za i=M.za j)
    {P Q:ℝ}(hPQ:P<Q)(hQ1:Q<P+1)(hPi:phaseAngle P=M.qa i)(hQj:phaseAngle Q=M.qa j):
    C.Ca.a∈gapSector hd C.Ca.a (C.Ca.J (M.za i)) P Q↔
      C.Cb.a∈gapSector hd C.Cb.a (C.Cb.J (M.zb i)) P Q:=by
  obtain ⟨N⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSFiniteWeakBundle.actual_get_complete_marking hd ha hb hCut C (m+1)
  let toDeep(k:M.X):N.X:=⟨k.1,by
    rw [N.Xleft]
    apply F.Xmono (Nat.le_succ m)
    change (k:ℂ)∈physicalFullPulledPhases S.base.left m C.x
    rw [←M.Xleft]
    exact k.2⟩
  have hDeepZa(k:M.X):N.za (toDeep k)=M.za k:=tendsto_nhds_unique (N.zaLand (toDeep k)) (M.zaLand k)
  have hDeepZb(k:M.X):N.zb (toDeep k)=M.zb k:=tendsto_nhds_unique (N.zbLand (toDeep k)) (M.zbLand k)
  have hDeepQa(k:M.X):N.qa (toDeep k)=M.qa k:=tendsto_nhds_unique (N.qaLim (toDeep k)) (M.qaLim k)
  have hDeepNe:toDeep i≠toDeep j:=fun h=>hij (Subtype.ext (congrArg (fun k:N.X=>(k:ℂ)) h))
  have hDeepStar:N.za (toDeep i)=N.za (toDeep j):=by rw [hDeepZa,hDeepZa,hStar]
  obtain ⟨k,hk⟩:=actual_marking_third_vertex C (Nat.succ_pos _) N (toDeep i)
  have h:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSCommonCriticalSide.actual_aligned_critical_pair_side hd (by have := C.hq;omega) ha hb hCut N C.hPer
    (actual_aligned_puzzle_marking_phases C F hAligned N) hDeepNe hDeepStar hk
    hPQ hQ1 (hPi.trans (hDeepQa i).symm) (hQj.trans (hDeepQa j).symm) 1
  simpa only [hDeepZa,hDeepZb,criticalOrbit_one_of_pos (show 0<d by omega)] using h

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSFiniteWeakBundle

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSFiniteWeakBundle
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ExteriorCovering GeneralMultibrot.JuliaConnectivity
open GeneralMultibrot.ActualAnchoredFinitePairCuts GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualAKLSMarkedPuzzleMap GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualAKLSVariableCompactGraph
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterPuzzleNest
open GeneralMultibrot.ActualParameterPulledMotion GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualAKLSCommonBaseWake GeneralMultibrot.ActualAKLSMotionAnalyticQC
open GeneralMultibrot.ActualAKLSAlignedSharedCharts GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualPairedRelativePuzzleMarking
open GeneralMultibrot.ActualPairedRelativePuzzleComponents GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualAKLSAlignedSharedCharts GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSMarkedDistinctVertex GeneralMultibrot.ActualAKLSCommonCriticalSide
open GeneralMultibrot.ActualAKLSMarkedSectorMap GeneralMultibrot.ActualAKLSVariableCompactGraph
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualAKLSMarkedPuzzleMap GeneralMultibrot.ActualAKLSCompactPointMotion
open GeneralMultibrot.ActualAKLSVariableCompactGraph
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3200000
set_option maxHeartbeats 3500000
set_option maxHeartbeats 5000000

/- Exact original declaration: GeneralMultibrot.ActualAKLSVariableCompactGraph.actual_common_critical_value_cell -/
theorem actual_common_critical_value_cell {d n m:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(F:PhaseFamily C)
    (hAligned:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→F.Ha m w=F.Hb m w)
    {s:ℝ}(hs:0<s)(H:ℂ≃ₜℂ)(hExt:ExteriorMark d hd C.Ca.a C.Cb.a s H)
    (hRay:exactRayMark d hd C.Ca.a C.Cb.a
      (pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))) H):
    H C.Ca.a∈connectedComponentIn
      (puzzleRegion hd C.Cb.a (pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))) s) C.Cb.a:=by
  classical
  obtain ⟨M⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSFiniteWeakBundle.actual_get_complete_marking hd ha hb hCut C m
  let A:=pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))
  let a':=C.Ca.a
  let b':=C.Cb.a
  let U:=puzzleRegion hd b' A s
  have hEqBase:=actual_aligned_base_portraits ha.1 C F hAligned
  have hEqA:A=pulledPhases d m (actualLandedPhases d hd C.Cb.a (C.Cb.J C.y)):=by dsimp [A];rw [hEqBase]
  have hEqPhase:=actual_aligned_puzzle_marking_phases C F hAligned M
  have haU:a'∈puzzleRegion hd a' A s:=by
    have h:=actual_criticalOrbit_avoids_fixed_depth_cut hd C.Ca.ha C.hxMod.periodic.2
      (R:=s*(d:ℝ)^m) (by positivity) 1 m
    rw [criticalOrbit_one_of_pos (by omega:d>0),mul_div_cancel_right₀ _ (by positivity)] at h
    exact h
  have hbU:b'∈U:=by
    have h:=actual_criticalOrbit_avoids_fixed_depth_cut hd C.Cb.ha C.hyMod.periodic.2
      (R:=s*(d:ℝ)^m) (by positivity) 1 m
    rw [criticalOrbit_one_of_pos (by omega:d>0),mul_div_cancel_right₀ _ (by positivity)] at h
    change b'∈puzzleRegion hd b' A s
    rw [hEqA]
    exact h
  have hHaU:H a'∈U:=by
    change H a'∈puzzleRegion hd b' A s
    rw [←actual_marked_puzzle_region_image hd C.Ca.ha.1 C.Cb.ha.1 hs H hExt hRay]
    exact mem_image_of_mem H haU
  have hRange:range M.qb=A:=M.qbRange.trans hEqA.symm
  have hRangeA:range M.qa=A:=M.qaRange
  haveI:Fintype M.X:=M.Fin.fintype
  have hX:M.X.Nonempty:=by
    obtain ⟨u,hu,v,hv,_⟩:=C.hTwo
    have he:u∈physicalFullPulledPhases S.base.left m C.x:=base_phase_mem_all_depths ha.1 C F hu m
    exact ⟨u,M.Xleft.symm ▸ he⟩
  let chooseAt(p:ℂ):M.X:=if h:∃i:M.X,M.za i=p then Classical.choose h else ⟨Classical.choose hX,Classical.choose_spec hX⟩
  let base(i:M.X):M.X:=chooseAt (M.za i)
  have hBase(i:M.X):M.za (base i)=M.za i:=by
    have h:∃j:M.X,M.za j=M.za i:=⟨i,rfl⟩
    simp only [base,chooseAt,dif_pos h]
    exact Classical.choose_spec h
  have hEq(i j:M.X)(h:M.za i=M.za j):base i=base j:=congrArg chooseAt h
  let J:Finset M.X:=Finset.univ.filter (fun i=>i≠base i)
  have hCover(i:M.X):i∈J∨∃j∈J,base j=i:=by
    by_cases he:i=base i
    · obtain ⟨j,hji,hj⟩:=M.two i
      have hB:base j=i:=(hEq j i hj).trans he.symm
      have hjs:j∈J:=by simp only [J,Finset.mem_filter,Finset.mem_univ,true_and,hB];exact hji
      exact Or.inr ⟨j,hjs,hB⟩
    · exact Or.inl (by simp [J,he])
  have hJ:J.Nonempty:=by
    obtain ⟨u,hu⟩:=hX
    rcases hCover ⟨u,hu⟩ with h|⟨j,hj,_⟩
    · exact ⟨_,h⟩
    · exact ⟨j,hj⟩
  have hBaseB(i:M.X):M.zb (base i)=M.zb i:=(M.stars (base i) i).1 (hBase i)
  have hKV:littleFill S.base.right.L⊆S.base.right.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.right.L.closureIn)
  have hGraph:=actual_compact_graph_same_component_iffAt hd s hs C.Cb.ha.1 M.qb (C.Cb.J∘M.zb) M.qbUnit M.qbInj M.qbLand
    base (fun i=>congrArg C.Cb.J (hBaseB i))
    (fun i j h=>hEq i j ((M.stars i j).2 (C.Cb.Ji (hKV (M.zbK i)) (hKV (M.zbK j)) h))) J hJ hCover
    (a:=b') (b:=H a')
  have hBGraph:=actual_compact_graph_component_eq_slit_at hd s hs C.Cb.ha.1 M.qb (C.Cb.J∘M.zb)
    M.qbUnit M.qbLand (a:=b') (hRange.symm ▸ hbU)
  rw [hRange] at hBGraph
  rw [←hBGraph,hGraph]
  intro i hi
  let j:=base i
  have hij:i≠j:=(Finset.mem_filter.1 hi).2
  have hStar:M.za i=M.za j:=(hBase i).symm
  have hStarB:M.zb i=M.zb j:=(hBaseB i).symm
  obtain ⟨P,Q,hPQ,hQ1,hPi,hQj⟩:=distinct_phases_ordered_angles (M.qbUnit i) (M.qbUnit j)
    (fun he=>hij (M.qbInj he))
  have hPiA:phaseAngle P=M.qa i:=hPi.trans (hEqPhase i).symm
  have hQjA:phaseAngle Q=M.qa j:=hQj.trans (hEqPhase j).symm
  have hPsource:P∈landingAngles d hd a' (C.Ca.J (M.za i)):=by
    change Tendsto (rayPt _ a' (phaseAngle P)) _ _
    rw [hPiA];exact M.qaLand i
  have hQsource:Q∈landingAngles d hd a' (C.Ca.J (M.za i)):=by
    change Tendsto (rayPt _ a' (phaseAngle Q)) _ _
    rw [hQjA,hStar];exact M.qaLand j
  have hPtarget:P∈landingAngles d hd b' (C.Cb.J (M.zb i)):=by
    change Tendsto (rayPt _ b' (phaseAngle P)) _ _
    rw [hPi];exact M.qbLand i
  have hQtarget:Q∈landingAngles d hd b' (C.Cb.J (M.zb i)):=by
    change Tendsto (rayPt _ b' (phaseAngle Q)) _ _
    rw [hQj,hStarB];exact M.qbLand j
  have hPA:phaseAngle P∈A:=hPi.symm ▸ (hRange ▸ mem_range_self i)
  have hQA:phaseAngle Q∈A:=hQj.symm ▸ (hRange ▸ mem_range_self j)
  have hSector:=actual_marked_oriented_sector_image hd C.Ca.ha.1 C.Cb.ha.1 hs H hExt hRay
    hPQ hQ1 hPA hQA hPsource hQsource hPtarget hQtarget
  have hHa: H a'∈gapSector hd b' (C.Cb.J (M.zb i)) P Q↔a'∈gapSector hd a' (C.Ca.J (M.za i)) P Q:=by
    rw [←hSector]
    exact H.injective.mem_set_image
  have hMatch:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSFiniteWeakBundle.actual_common_marking_pair_side_any_depth hd ha hb hCut C F hAligned M hij hStar hPQ hQ1 hPiA hQjA
  have hSide:b'∈gapSector hd b' (C.Cb.J (M.zb i)) P Q↔H a'∈gapSector hd b' (C.Cb.J (M.zb i)) P Q:=
    hMatch.symm.trans hHa.symm
  have hPL:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b' (phaseAngle P)) (𝓝[>]0) (𝓝 (C.Cb.J (M.zb i))):=hPtarget
  have hQL:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b' (phaseAngle Q)) (𝓝[>]0) (𝓝 (C.Cb.J (M.zb i))):=hQtarget
  have hOff(w:ℂ)(hw:w∈U):w∉actualClosedRay hd b' P (C.Cb.J (M.zb i))∪actualClosedRay hd b' Q (C.Cb.J (M.zb i)):=by
    intro he
    apply hw.2
    rcases he with he|he
    · rw [closedRay_phase_eq] at he
      rcases he with he|⟨t,ht,he⟩
      · exact ⟨phaseAngle P,hPA,Or.inr ((mem_singleton_iff.1 he).symm ▸ hPL)⟩
      · exact ⟨phaseAngle P,hPA,Or.inl ⟨t,ht,he⟩⟩
    · rw [closedRay_phase_eq] at he
      rcases he with he|⟨t,ht,he⟩
      · exact ⟨phaseAngle Q,hQA,Or.inr ((mem_singleton_iff.1 he).symm ▸ hQL)⟩
      · exact ⟨phaseAngle Q,hQA,Or.inl ⟨t,ht,he⟩⟩
  have h:=actual_pair_at_same_oriented_side hd C.Cb.ha.1 hs hPQ hQ1 hPtarget hQtarget
    (hOff _ hbU) (hOff _ hHaU) hbU.1 hHaU.1 hSide
  simpa only [hPi,hQj,j,Function.comp_apply] using h

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSFiniteWeakBundle

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSFavoritePhysicalBundle
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualAKLSAlignedSharedCharts GeneralMultibrot.ActualAKLSCommonCriticalCell GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSCommonBaseSeed GeneralMultibrot.ActualAKLSMarkedRayLift
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.ActualAKLSMarkedPuzzleMap
open GeneralMultibrot.ActualAKLSCompactPointMotion GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSFiniteWeakPseudoConj
open GeneralMultibrot.ActualAKLSWeakFixedCritical
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3500000

/- Exact original declaration: GeneralMultibrot.ActualAKLSWeakFixedCritical.actual_finite_normalized_weak_pseudoconjugacies_fixed -/
theorem actual_finite_normalized_weak_pseudoconjugacies_fixed {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(F:PhaseFamily C)
    (hAligned:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→F.Ha m w=F.Hb m w):
    ∃R>0,∀m:ℕ,∃H:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧(0<m→H 0=0)∧
      ExteriorMark d hd C.Ca.a C.Cb.a (R/(d:ℝ)^m) H∧
      exactRayMark d hd C.Ca.a C.Cb.a
        (pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))) H:=by
  let A:=actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)
  let a':=C.Ca.a
  let b':=C.Cb.a
  have hBase:=actual_aligned_base_portraits ha.1 C F hAligned
  have hQ:=actual_shared_chart_base_phase_period ha.1 C F
  obtain ⟨R,hR,H₀,β₀,hH₀,hE₀,hRay₀⟩:=
    actual_common_base_QC_seed hd (by have := C.hq;omega) C.Ca.ha C.Cb.ha C.hxMod C.hyMod hBase hQ C.hDivA
  refine ⟨R,hR,?_⟩
  intro m
  induction m with
  | zero=>
    have hPull:pulledPhases d 0 A=A:=by
      ext u
      simp only [pulledPhases,mem_setOf_eq,pow_zero,pow_one]
      exact ⟨And.right,fun h=>⟨h.1,h⟩⟩
    exact ⟨H₀,β₀,hH₀,fun h=>False.elim (Nat.not_lt_zero 0 h),by simpa only [pow_zero,div_one] using hE₀,by rw [hPull];exact hRay₀⟩
  | succ m ih=>
    obtain ⟨H,β,hH,_,hExt,hRay⟩:=ih
    let s:=R/(d:ℝ)^m
    let B:=pulledPhases d m A
    have hs:0<s:=by dsimp [s];positivity
    obtain ⟨M⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSFiniteWeakBundle.actual_get_complete_marking hd ha hb hCut C m
    have hB:range M.qb=B:=by rw [M.qbRange];dsimp [B,A];rw [hBase]
    have hFin:B.Finite:=pulledPhases_finite hd ((ActualEventualPhaseForbidden.eventualPhaseSet_finite hd (by have := C.hq;omega:0<C.q)).subset hQ)
    have hLand:∀u∈B,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b' u) (𝓝[>]0) (𝓝 z):=by
      intro u hu
      obtain ⟨i,rfl⟩:=hB.symm ▸ hu
      exact ⟨C.Cb.J (M.zb i),M.qbLand i⟩
    have hNorm:∀u∈B,‖u‖=1:=fun _ hu=>hu.1
    have hOpen: IsOpen (puzzleRegion hd b' B s):=(actual_puzzle_region_open_bounded hd C.Cb.ha.1 hFin hNorm hLand s).1
    let Hh:=hH.1.1.homeomorph H
    have hCell:H a'∈connectedComponentIn (puzzleRegion hd b' B s) b':=
      GeneralMultibrot.FullFiberSpecialized.ActualAKLSFiniteWeakBundle.actual_common_critical_value_cell hd ha hb hCut C F hAligned hs Hh hExt hRay
    obtain ⟨K,βK,hK,hVal,hKE,hKR⟩:=actual_preserve_marked_graph_after_critical_correction hd
      C.Ca.ha.1 C.Cb.ha.1 hs hH hExt hRay hOpen hCell
    obtain ⟨L,βL,hL,_,hL0,hConj,hLE⟩:=actual_normalized_polynomial_QC_lift hd C.Ca.ha.1 C.Cb.ha.1 hs hK hVal hKE
    have hLR:=actual_QC_lift_preserves_pulled_rays hd C.Ca.ha.1 C.Cb.ha.1 hL.1.1 hConj
      (show 0<s/(d:ℝ) by positivity) hLE hKR
    have hS:s/(d:ℝ)=R/(d:ℝ)^(m+1):=by dsimp [s];rw [div_div,pow_succ]
    rw [hS] at hLE
    rw [actual_pull_one_pulledPhases] at hLR
    exact ⟨L,βL,hL,fun _=>hL0,hLE,hLR⟩

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSFavoritePhysicalBundle

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSFavoritePhysicalBundle
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualAKLSAlignedSharedCharts GeneralMultibrot.ActualAKLSCommonCriticalCell GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSCommonBaseSeed GeneralMultibrot.ActualAKLSMarkedRayLift
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.ActualAKLSMarkedPuzzleMap
open GeneralMultibrot.ActualAKLSCompactPointMotion GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSFiniteWeakPseudoConj
open GeneralMultibrot.ActualAKLSWeakFixedCritical
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3500000

/- Exact original declaration: GeneralMultibrot.ActualAKLSWeakFixedCritical.actual_weak_fixed_critical_at_unit_height -/
theorem actual_weak_fixed_critical_at_unit_height {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(F:PhaseFamily C)
    (hAligned:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→F.Ha m w=F.Hb m w):
    ∀m:ℕ,0<m→∃H:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧H 0=0∧
      ExteriorMark d hd C.Ca.a C.Cb.a (1/(d:ℝ)^m) H∧
      exactRayMark d hd C.Ca.a C.Cb.a
        (pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))) H:=by
  let A:=actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)
  obtain ⟨R,hR,hAll⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSFavoritePhysicalBundle.actual_finite_normalized_weak_pseudoconjugacies_fixed hd ha hb hCut C F hAligned
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  obtain ⟨L,hL⟩:=((tendsto_pow_atTop_atTop_of_one_lt hdR).eventually_gt_atTop R).exists
  have hL' : R/(d:ℝ)^L≤1:=(div_le_one (by positivity)).2 hL.le
  have hF:MapsTo (fun z:ℂ=>z^d) A A:=actual_fixed_portrait_forward hd C.Ca.ha.1 C.hxMod.periodic.2
  have hMono:Monotone (fun m=>pulledPhases d m A):=
    monotone_nat_of_le_succ fun _=>pulledPhases_forward_nested hF
  intro m hm
  obtain ⟨H,β,hH,hH0,hExt,hRay⟩:=hAll (m+L)
  have he:R/(d:ℝ)^(m+L)≤1/(d:ℝ)^m:=by
    rw [pow_add,mul_comm ((d:ℝ)^m) ((d:ℝ)^L),←div_div]
    exact div_le_div_of_nonneg_right hL' (by positivity)
  refine ⟨H,β,hH,hH0 (by omega),fun z hz=>hExt z (he.trans_lt hz),?_⟩
  intro w hw
  exact hRay w (hMono (by omega) hw)

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSFavoritePhysicalBundle

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualAKLSAlignedSharedCharts
open GeneralMultibrot.ActualAKLSPhysicalNestData GeneralMultibrot.ActualAKLSClosedFavoriteTower
open GeneralMultibrot.ActualAKLSFavoriteBoundaryChain GeneralMultibrot.ActualAKLSUniformTerminalDiskMaps
open GeneralMultibrot.ActualAKLSBaseFavoriteDiskSeed GeneralMultibrot.ActualAKLSPhysicalDiskComparison
open GeneralMultibrot.ActualAKLSWeakFixedCritical GeneralMultibrot.ActualAKLSClosedFavoriteCoordinates
open GeneralMultibrot.ActualAKLSBlaschkeCollar
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualAKLSCommonBaseSeed GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualKLRingModuli GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualAKLSCanonicalBoundaryLift GeneralMultibrot.ActualAKLSMarkedPuzzleMap
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.ActualAKLSMarkedRayLift
open GeneralMultibrot.ActualAKLSFavoriteUniformPhysical
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 6500000

/- Exact original declaration: GeneralMultibrot.ActualAKLSFavoriteUniformPhysical.actual_uniform_favorite_physical_comparisons -/
theorem actual_uniform_favorite_physical_comparisons {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(F:PhaseFamily C)
    (hAligned:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→F.Ha m w=F.Hb m w)
    (N:PhysicalFavoriteNest hd C.Ca.a (C.Ca.J C.x) 1)
    (M:PhysicalFavoriteNest hd C.Cb.a (C.Cb.J C.y) 1)
    (hDepth:∀i,N.depth i=M.depth i)
    (hTimes:∀i,(N.step i).t=(M.step i).t)
    {δ:ℝ}(hδ:0<δ)
    (hModA:∀i,δ≤physicalMod (centralPiece hd C.Ca.a (C.Ca.J C.x) 1 (N.depth i+1))
      (centralPiece hd C.Ca.a (C.Ca.J C.x) 1 (N.depth i+1+(N.step i).r)))
    (hModB:∀i,δ≤physicalMod (centralPiece hd C.Cb.a (C.Cb.J C.y) 1 (M.depth i+1))
      (centralPiece hd C.Cb.a (C.Cb.J C.y) 1 (M.depth i+1+(M.step i).r))):
    let U(i:ℕ):=centralPiece hd C.Ca.a (C.Ca.J C.x) 1 (N.depth i+1)
    let V(i:ℕ):=centralPiece hd C.Cb.a (C.Cb.J C.y) 1 (M.depth i+1)
    let A:=actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)
    ∃K≥1,∀i:ℕ,∃H:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
       NoWanderingDomains.IsQCAnalytic H β∧H 0=0∧
       ExteriorMark d hd C.Ca.a C.Cb.a (1/(d:ℝ)^(N.depth i+1)) H∧
       exactRayMark d hd C.Ca.a C.Cb.a (pulledPhases d (N.depth i+1) A) H∧
       H '' U i=V i∧
       ∃L:closure (U i)≃ₜclosure (V i),∃T:ℂ→ℂ,
         (∀z:closure (U i),T z=L z)∧T 0=0∧
         (∀z:closure (U i),(z:ℂ)∉U i→(L z:ℂ)=H z)∧
         (∀x∈U i,∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
           NoWanderingDomains.IsQCAnalytic g b∧g=ᶠ[𝓝 x]T)∧
         (∀ᵐ z:ℂ,z∈U i→DifferentiableAt ℝ T z∧dz T z≠0∧ratio T z≤(K-1)/(K+1)):=by
  intro U V A
  let k(i:ℕ):=N.depth i+1
  let t(i:ℕ):=(N.step i).t
  let a':=C.Ca.a
  let b':=C.Cb.a
  let x':=C.Ca.J C.x
  let y':=C.Cb.J C.y
  have hUV(i:ℕ):V i=centralPiece hd b' y' 1 (k i):=by dsimp [V,k];rw [hDepth]
  have hA:=actual_aligned_base_portraits ha.1 C F hAligned
  obtain ⟨ua,Da,_,hp,hua,η,hη,hRetA⟩:=
    actual_closed_favorite_tower hd C.Ca.ha C.hxMod C.hDivA one_pos N hδ hModA
  obtain ⟨vb,Db,_,_,hvb,ν,hν,hRetB⟩:=
    actual_closed_favorite_tower hd C.Cb.ha C.hyMod C.hDivB one_pos M hδ hModB
  let p:ℝ:=1-Real.exp (-(2*Real.pi*(δ⁻¹+1)+1))
  let u(i:ℕ):ℂ:=(Da i).ψ 0
  let v(i:ℕ):ℂ:=(Db i).ψ 0
  have hWeak(i:ℕ):∃H:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧H 0=0∧
      ExteriorMark d hd a' b' (1/(d:ℝ)^(k i)) H∧
      exactRayMark d hd a' b' (pulledPhases d (k i) A) H:=
    GeneralMultibrot.FullFiberSpecialized.ActualAKLSFavoritePhysicalBundle.actual_weak_fixed_critical_at_unit_height hd ha hb hCut C F hAligned (k i) (by dsimp [k];omega)
  choose H β hQC hH0 hE hRay using hWeak
  let Hh(i:ℕ):ℂ≃ₜℂ:=(hQC i).1.1.homeomorph (H i)
  have hRegA(i:ℕ): (0:ℂ)∈puzzleRegion hd a' (pulledPhases d (k i) A) (1/(d:ℝ)^(k i)):=by
    simpa only [criticalOrbit_zero] using
      actual_criticalOrbit_avoids_fixed_depth_cut hd C.Ca.ha C.hxMod.periodic.2 (R:=1) one_pos 0 (k i)
  have hMap(i:ℕ):Hh i '' U i=V i:=by
    have he:=actual_marked_puzzle_component_image hd C.Ca.ha.1 C.Cb.ha.1
      (show 0<1/(d:ℝ)^(k i) by positivity) (Hh i) (hE i) (hRay i) (hRegA i)
    have hH: Hh i 0=0:=hH0 i
    rw [hH] at he
    rw [hUV i,centralPiece,←hA]
    exact he
  have hUJ(i:ℕ):TauCeti.IsJordanDomain (U i):=actual_central_piece_jordan hd C.Ca.ha C.hxMod C.hDivA one_pos _
  have hVJ(i:ℕ):TauCeti.IsJordanDomain (V i):=actual_central_piece_jordan hd C.Cb.ha C.hyMod C.hDivB one_pos _
  let h(i:ℕ):ℂ→ℂ:=(Db i).ψ ∘ Hh i ∘ (Da i).φ
  have hHbd(i:ℕ):ContinuousOn (h i) (sphere (0:ℂ) 1)∧MapsTo (h i) (sphere 0 1) (sphere 0 1):=
    actual_boundary_disk_map (hUJ i).isOpen (hVJ i).isOpen (Da i) (Db i) (Hh i) (hMap i)
  have hComm(i:ℕ):∀z∈frontier (U (i+1)),
      (criticalIter d b')^[t i] (Hh (i+1) z)=Hh i ((criticalIter d a')^[t i] z):=by
    have hk:k (i+1)=k i+t i:=by
      have:=(N.step i).depth
      dsimp [k,t];omega
    have hHeight:(1/(d:ℝ)^(k i))/(d:ℝ)^(t i)=1/(d:ℝ)^(k (i+1)):=by
      rw [div_div,←pow_add,hk]
    have hPh:pulledPhases d (t i) (pulledPhases d (k i) A)=pulledPhases d (k (i+1)) A:=by
      rw [pulledPhases_add_exact,hk]
    have hE':ExteriorMark d hd a' b' ((1/(d:ℝ)^(k i))/(d:ℝ)^(t i)) (Hh (i+1)):=by
      rw [hHeight];exact hE _
    have hR':exactRayMark d hd a' b' (pulledPhases d (t i) (pulledPhases d (k i) A)) (Hh (i+1)):=by
      rw [hPh];exact hRay _
    have hRegOpen:IsOpen (puzzleRegion hd a' (pulledPhases d (k (i+1)) A)
      (1/(d:ℝ)^(k (i+1)))):=by
      -- Actual region is open by the checked finite phase lattice
      -- and actual landed-ray pullbacks.
      have hQ:=actual_shared_chart_base_phase_period ha.1 C F
      have hF:A.Finite:=(ActualEventualPhaseForbidden.eventualPhaseSet_finite hd (by have := C.hq;omega:0<C.q)).subset hQ
      have hFin:=pulledPhases_finite (n:=k (i+1)) hd hF
      have hL:∀w∈pulledPhases d (k (i+1)) A,∃z:ℂ,Tendsto
        (rayPt (fun p=>globalChi d hd p.1 p.2) a' w) (𝓝[>]0) (𝓝 z):=by
        intro w hw
        obtain ⟨z,_,_,hL⟩:=RayPullbackLanding.ray_landing_pullback_iterate hd (globalChart d hd)
          C.Ca.ha.1 hw.1 (k (i+1)) hw.2.2
        exact ⟨z,hL⟩
      exact (ActualPuzzleDomainMapping.actual_puzzle_region_open_bounded hd C.Ca.ha.1
        hFin (fun _ hw=>hw.1) hL _).1
    intro z hz
    have hGraph:=actual_puzzle_component_frontier_in_graph hd (z:=0) hRegOpen hz
    rw [←hHeight,←hPh] at hGraph
    exact actual_canonical_cut_iterate_commutation hd C.Ca.ha.1 C.Cb.ha.1
      (by positivity) (Hh i).continuous (Hh (i+1)).continuous (hE i) hE' (hRay i) hR' z hGraph
  have hLift(i:ℕ)(z:ℂ)(hz:z∈sphere 0 1):
      markedBlaschke d (v (i+1)) (ν i) (h (i+1) z)=h i (markedBlaschke d (u (i+1)) (η i) z):=by
    have hMb:=actual_favorite_return_maps_closure hd C.Cb.ha C.hyMod one_pos M i
    rw [←hTimes i] at hMb
    have hEb:=hRetB i
    rw [←hTimes i] at hEb
    exact actual_favorite_boundary_Blaschke_lift
      (hUJ i).isOpen (hUJ (i+1)).isOpen (hVJ i).isOpen (hVJ (i+1)).isOpen
      (Da i) (Da (i+1)) (Db i) (Db (i+1)) (Hh i) (Hh (i+1)) (hMap i) (hMap (i+1))
      (actual_favorite_return_maps_closure hd C.Ca.ha C.hxMod one_pos N i) hMb
      (hComm i) (η:=η i) (ν:=ν i) (hRetA i) hEb z hz
  have hSeed:∀r∈Ioo (0:ℝ) 1,∃G:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G b∧BijOn G (ball (0:ℂ) 1) (ball 0 1)∧
      (∀z:ℂ,‖z‖≤r→G z=z)∧EqOn G (h 0) (sphere 0 1):=by
    intro r hr
    have hua':ua 0∈U 0:=by rw [←(Da 0).φ0];exact (Da 0).φb.mapsTo (mem_ball_self one_pos)
    have hvb':vb 0∈V 0:=by rw [←(Db 0).φ0];exact (Db 0).φb.mapsTo (mem_ball_self one_pos)
    exact actual_base_favorite_disk_seed (hUJ 0) (hVJ 0) hua' hvb' (Da 0) (Db 0)
      (Hh 0) (hQC 0) (hMap 0) hr.1 hr.2
  obtain ⟨K,hK,hAll⟩:=actual_uniform_terminal_disk_comparisons hd hp.1 hp.2
    u v η ν hua hvb hη hν h (fun i=>(hHbd i).1) (fun i=>(hHbd i).2) hLift hSeed
  refine ⟨K,hK,?_⟩
  intro i
  obtain ⟨G,bG,hG,hGD,hGDist,hG0,hGB⟩:=hAll i
  have h0A:(0:ℂ)∈U i:=(actual_central_piece_base_properties (l:=k i) hd C.Ca.ha C.hxMod one_pos).2.2.2.2
  have h0B:(0:ℂ)∈V i:=(actual_central_piece_base_properties (l:=M.depth i+1) hd C.Cb.ha C.hyMod one_pos).2.2.2.2
  obtain ⟨L,T,hTL,hT0,hBdry,hLocal,hAE⟩:=actual_physical_closed_disk_comparison
    (hUJ i) (hVJ i) (Da i) (Db i) h0A h0B (Hh i) (hMap i) hG hGD hK hGDist hG0 hGB
  exact ⟨Hh i,β i,hQC i,hH0 i,hE i,hRay i,hMap i,L,T,hTL,hT0,hBdry,hLocal,hAE⟩

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSOverwriteGeometricBundle
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
open GeneralMultibrot.ActualAKLSCanonicalBoundaryLift GeneralMultibrot.ActualAKLSMarkedRayLift
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.ActualPuzzlePullbackRecurrence
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualAKLSPuzzleSeamContacts GeneralMultibrot.ActualAKLSVariableCompactGraph
open GeneralMultibrot.ActualAKLSCanonicalBoundaryLift GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.ActualAKLSOutsideConjugacyRatio
open GeneralMultibrot.ActualAKLSUniformCentralOverwrite GeneralMultibrot.ActualAKLSCanonicalGraphAgreement
open GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualAKLSCanonicalBoundaryLift
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualAKLSAlignedSharedCharts
open GeneralMultibrot.ActualAKLSCommonBaseSeed GeneralMultibrot.ActualAKLSCommonCriticalCell
open GeneralMultibrot.ActualAKLSFiniteWeakPseudoConj GeneralMultibrot.ActualAKLSCompactPointMotion
open GeneralMultibrot.ActualAKLSMarkedPuzzleMap GeneralMultibrot.ActualAKLSMarkedRayLift
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSCanonicalGraphAgreement
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 1800000
set_option maxHeartbeats 2600000
set_option maxHeartbeats 6500000

/- Exact original declaration: GeneralMultibrot.ActualAKLSCanonicalGraphAgreement.actual_central_overwrite_step -/
theorem actual_central_overwrite_step {d n m:ℕ}(hd:2≤d)(hm:0<m)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(F:PhaseFamily C)
    (hAligned:∀j w,w∈physicalFullPulledPhases S.base.left j C.x→F.Ha j w=F.Hb j w)
    (H:ℂ≃ₜℂ){β:NoWanderingDomains.BeltramiCoeff}(hH:NoWanderingDomains.IsQCAnalytic H β)
    (hH0:H 0=0)
    (hE:ExteriorMark d hd C.Ca.a C.Cb.a (1/(d:ℝ)^m) H)
    (hRay:exactRayMark d hd C.Ca.a C.Cb.a
      (pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))) H)
    {S₀:Set ℂ}(hS₀:IsClosed S₀)(hNull:volume S₀=0)
    (hFX:∀ᵐ y:ℝ,{x:ℝ|(⟨x,y⟩:ℂ)∈S₀}.Finite)
    (hFY:∀ᵐ x:ℝ,{y:ℝ|(⟨x,y⟩:ℂ)∈S₀}.Finite)
    {K:ℝ}(hK:1≤K)(hβK:β.K≤K):
    let U:=centralPiece hd C.Ca.a (C.Ca.J C.x) 1 m
    let V:=centralPiece hd C.Cb.a (C.Cb.J C.y) 1 m
    ∀(L:closure U≃ₜclosure V)(T:ℂ→ℂ),
      frontier U⊆S₀→(∀z:closure U,T z=L z)→T 0=0→
      (∀z:closure U,(z:ℂ)∉U→(L z:ℂ)=H z)→
      (∀x∈U,∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic g b∧g=ᶠ[𝓝 x]T)→
      (∀ᵐ z:ℂ,z∈U→DifferentiableAt ℝ T z∧dz T z≠0∧ratio T z≤(K-1)/(K+1))→
      ∃J:ℂ≃ₜℂ,∃βJ:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic J βJ∧βJ.K≤K∧J 0=0∧
        ExteriorMark d hd C.Ca.a C.Cb.a (1/(d:ℝ)^m) J∧
        exactRayMark d hd C.Ca.a C.Cb.a
          (pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))) J∧
        EqOn J T (closure U)∧∀z∉U,criticalIter d C.Cb.a (J z)=H (criticalIter d C.Ca.a z):=by
  intro U V L T hFront hT hT0 hBD hLocal hInner
  let a':=C.Ca.a
  let b':=C.Cb.a
  let x':=C.Ca.J C.x
  let y':=C.Cb.J C.y
  let A:=actualLandedPhases d hd a' x'
  let j:=m-1
  let s:ℝ:=1/(d:ℝ)^m
  let s':ℝ:=1/(d:ℝ)^j
  have hj:j+1=m:=by dsimp [j];omega
  have hs:0<s:=by dsimp [s];positivity
  have hs':0<s':=by dsimp [s'];positivity
  have heS:s'/(d:ℝ)=s:=by dsimp [s',s];rw [div_div,←pow_succ,hj]
  have hSS:s≤s':=by
    rw [←heS]
    exact div_le_self hs'.le (by exact_mod_cast (show 1≤d by omega))
  have hBase:A=actualLandedPhases d hd b' y':=actual_aligned_base_portraits ha.1 C F hAligned
  have hForward:MapsTo (fun z:ℂ=>z^d) A A:=actual_fixed_portrait_forward hd C.Ca.ha.1 C.hxMod.periodic.2
  have hMono:Monotone (fun k=>pulledPhases d k A):=monotone_nat_of_le_succ
    fun _=>pulledPhases_forward_nested hForward
  have hjm:j≤m:=by omega
  have hEpre:ExteriorMark d hd a' b' s' H:=fun z hz=>hE z (hSS.trans_lt hz)
  have hRpre:exactRayMark d hd a' b' (pulledPhases d j A) H:=
    fun z hz=>hRay z (hMono hjm hz)
  let W:=puzzleRegion hd a' (pulledPhases d j A) s'
  let W':=puzzleRegion hd b' (pulledPhases d j A) s'
  let X:=connectedComponentIn W a'
  let Y:=connectedComponentIn W' b'
  have hQ:=actual_shared_chart_base_phase_period ha.1 C F
  have hFinA:A.Finite:=(ActualEventualPhaseForbidden.eventualPhaseSet_finite hd (by have:=C.hq;omega:0<C.q)).subset hQ
  have hLandA:∀u∈A,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a' u) (𝓝[>]0) (𝓝 z):=
    fun _ hu=>⟨x',hu.2⟩
  have hLandB:∀u∈A,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b' u) (𝓝[>]0) (𝓝 z):=
    fun u hu=>⟨y',(show u∈actualLandedPhases d hd b' y' from hBase ▸ hu).2⟩
  have h0RegA:(0:ℂ)∈puzzleRegion hd a' (pulledPhases d m A) s:=by
    simpa only [criticalOrbit_zero] using
      actual_criticalOrbit_avoids_fixed_depth_cut hd C.Ca.ha C.hxMod.periodic.2 (R:=1) one_pos 0 m
  have h0RegB:(0:ℂ)∈puzzleRegion hd b' (pulledPhases d m A) s:=by
    rw [hBase]
    simpa only [criticalOrbit_zero] using
      actual_criticalOrbit_avoids_fixed_depth_cut hd C.Cb.ha C.hyMod.periodic.2 (R:=1) one_pos 0 m
  have h0U:(0:ℂ)∈U:=mem_connectedComponentIn h0RegA
  have h0V:(0:ℂ)∈V:=by
    change (0:ℂ)∈connectedComponentIn (puzzleRegion hd b' (pulledPhases d m (actualLandedPhases d hd b' y')) s) 0
    rw [←hBase]
    exact mem_connectedComponentIn h0RegB
  have hPreA:U=criticalIter d a' ⁻¹' X:=by
    have h:=actual_puzzle_depth_component_step hd C.Ca.ha.1 hFinA hLandA (R:=1) one_pos j
      (x:=0) (by rw [hj];exact h0RegA)
    dsimp only at h
    rw [hj,PolynomialCovering.criticalIter_zero (by omega)] at h
    exact h.2.2 h0U
  have hPreB:V=criticalIter d b' ⁻¹' Y:=by
    have h:=actual_puzzle_depth_component_step hd C.Cb.ha.1 hFinA hLandB (R:=1) one_pos j
      (x:=0) (by rw [hj];exact h0RegB)
    dsimp only at h
    rw [hj,PolynomialCovering.criticalIter_zero (by omega)] at h
    rw [show V=connectedComponentIn (puzzleRegion hd b' (pulledPhases d m A) s) 0 by
      dsimp [V,centralPiece];rw [←hBase]]
    exact h.2.2 (mem_connectedComponentIn h0RegB)
  have hRegW:a'∈W:=by
    have h:=actual_criticalOrbit_avoids_fixed_depth_cut hd C.Ca.ha C.hxMod.periodic.2 (R:=1) one_pos 1 j
    rwa [criticalOrbit_one_of_pos (by omega:d>0)] at h
  have hRegW':b'∈W':=by
    change b'∈puzzleRegion hd b' (pulledPhases d j A) s'
    rw [hBase]
    have h:=actual_criticalOrbit_avoids_fixed_depth_cut hd C.Cb.ha C.hyMod.periodic.2 (R:=1) one_pos 1 j
    rwa [criticalOrbit_one_of_pos (by omega:d>0)] at h
  have hCell:H a'∈Y:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSFiniteWeakBundle.actual_common_critical_value_cell hd ha hb hCut C F hAligned hs' H hEpre hRpre
  have hHX:H '' X=Y:=by
    have h:=actual_marked_puzzle_component_image hd C.Ca.ha.1 C.Cb.ha.1 hs'
      H hEpre hRpre hRegW
    rw [←connectedComponentIn_eq hCell] at h
    exact h
  have hW'o:IsOpen W':=by
    have hLand:∀u∈pulledPhases d j A,∃z:ℂ,Tendsto
        (rayPt (fun p=>globalChi d hd p.1 p.2) b' u) (𝓝[>]0) (𝓝 z):=by
      intro u hu
      obtain ⟨z,hz⟩:=hLandB _ hu.2
      obtain ⟨w,_,_,hw⟩:=RayPullbackLanding.ray_landing_pullback_iterate hd (globalChart d hd) C.Cb.ha.1 hu.1 j hz
      exact ⟨w,hw⟩
    exact (actual_puzzle_region_open_bounded hd C.Cb.ha.1
      (pulledPhases_finite hd hFinA) (fun _ hu=>hu.1) hLand s').1
  have hYo:IsOpen Y:=hW'o.connectedComponentIn
  have hYc:IsConnected Y:=⟨⟨_,mem_connectedComponentIn hRegW'⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨D,bD,hD,hVal,hDOut⟩:=actual_qc_move_inside_open_component hYo hYc hCell (mem_connectedComponentIn hRegW')
  let Q:=D ∘ H
  obtain ⟨bQ,hQ'⟩:=qc_comp hD hH
  have hQ0:Q a'=b':=hVal
  have hQE:ExteriorMark d hd a' b' s' Q:=by
    intro z hz
    have hHz:H z∈{w:ℂ|s'<greenPotential d b' w}:=
      actual_exteriorMark_high_image hd C.Ca.ha.1 C.Cb.ha.1 hs' hEpre ▸ mem_image_of_mem H hz
    have hOff:H z∉Y:=fun he=>(show s'<greenPotential d b' (H z) from hHz).not_gt
      (connectedComponentIn_subset _ _ he).1
    change 0<greenPotential d b' (D (H z))∧globalPhi d hd b' (D (H z))=globalPhi d hd a' z
    rw [hDOut _ hOff]
    exact hEpre z hz
  have hQR:exactRayMark d hd a' b' (pulledPhases d j A) Q:=by
    intro u hu w hw
    have he:=hRpre u hu w hw
    let z:=rayPt (fun p=>globalChi d hd p.1 p.2) b' u w
    have hOff:z∉Y:=fun hz=>(connectedComponentIn_subset _ _ hz).2
      ⟨u,hu,Or.inl ⟨w,hw,rfl⟩⟩
    change D (H (rayPt _ a' u w))=z
    rw [he,hDOut _ hOff]
  obtain ⟨L₀,bL₀,hL₀,_,hL00,hConj,hLE⟩:=actual_normalized_polynomial_QC_lift hd
    C.Ca.ha.1 C.Cb.ha.1 hs' hQ' hQ0 hQE
  let P:=hL₀.1.1.homeomorph L₀
  have hLR:=actual_QC_lift_preserves_pulled_rays hd C.Ca.ha.1 C.Cb.ha.1 hL₀.1.1
    hConj (show 0<s'/(d:ℝ) by positivity) hLE hQR
  rw [actual_pull_one_pulledPhases,hj] at hLR
  rw [heS] at hLE
  have hPMap:P '' U=V:=by
    have he:=actual_marked_puzzle_component_image hd C.Ca.ha.1 C.Cb.ha.1 hs P hLE hLR h0RegA
    have hP0:P 0=0:=hL00
    rw [hP0] at he
    rw [show V=connectedComponentIn (puzzleRegion hd b' (pulledPhases d m A) s) 0 by
      dsimp [V,centralPiece];rw [←hBase]]
    exact he
  have hOutside:∀z∉U,criticalIter d b' (P z)=H (criticalIter d a' z):=by
    intro z hz
    have hZa:criticalIter d a' z∉X:=fun h=>hz (hPreA.symm ▸ h)
    have hHb:H (criticalIter d a' z)∉Y:=fun h=>hZa (H.injective.mem_set_image.1 (hHX.symm ▸ h))
    calc criticalIter d b' (P z)=D (H (criticalIter d a' z)):=hConj z
         _=H (criticalIter d a' z):=hDOut _ hHb
  have hUo:IsOpen U:=(actual_central_piece_jordan hd C.Ca.ha C.hxMod C.hDivA one_pos m).isOpen
  have hVo:IsOpen V:=(actual_central_piece_jordan hd C.Cb.ha C.hyMod C.hDivB one_pos m).isOpen
  have hRegO:IsOpen (puzzleRegion hd a' (pulledPhases d m A) s):=by
    have hLand:∀u∈pulledPhases d m A,∃z:ℂ,Tendsto
        (rayPt (fun p=>globalChi d hd p.1 p.2) a' u) (𝓝[>]0) (𝓝 z):=by
      intro u hu
      obtain ⟨z,hz⟩:=hLandA _ hu.2
      obtain ⟨w,_,_,hw⟩:=RayPullbackLanding.ray_landing_pullback_iterate hd (globalChart d hd) C.Ca.ha.1 hu.1 m hz
      exact ⟨w,hw⟩
    exact (actual_puzzle_region_open_bounded hd C.Ca.ha.1 (pulledPhases_finite hd hFinA)
      (fun _ hu=>hu.1) hLand s).1
  have hGraph:=actual_puzzle_component_frontier_in_graph hd (z:=0) hRegO
  have hAgreement:=actual_canonical_graph_agreement hd C.Ca.ha.1 C.Cb.ha.1 hs H.continuous
    P.continuous hE hLE hRay hLR
  have hBD':∀z:closure U,(z:ℂ)∉U→(L z:ℂ)=P z:=by
    intro z hz
    exact (hBD z hz).trans (hAgreement (hGraph (hUo.frontier_eq.symm ▸ ⟨z.2,hz⟩)))
  have hEqOut:EqOn (criticalIter d b' ∘ P) (H ∘ criticalIter d a') (closure U)ᶜ:=
    fun z hz=>hOutside z (fun he=>hz (subset_closure he))
  have hR:=actual_outside_poly_conjugacy_ratio hd hH (show NoWanderingDomains.IsQCAnalytic P bL₀ from hL₀)
    (show P 0=0 from hL00) isClosed_closure.isOpen_compl hEqOut
  have hRatioH:=local_qc_ae_ratio hH hK hβK
  have hPull:=ae_criticalIter d (by omega:0<d) a' hRatioH
  have hOuter:∀ᵐ z:ℂ,z∉closure U→ ratio P z≤(K-1)/(K+1):=by
    filter_upwards [hR,hPull] with z hz hw hzO
    rw [hz hzO];exact hw.2.2
  obtain ⟨J,βJ,hJ,hJK,hJT,hJP,hJMap⟩:=actual_uniform_central_QC_overwrite hUo hVo hS₀ hFront
    hNull hFX hFY P hL₀ hPMap L hBD' hT hK hOuter hInner hLocal
  refine ⟨J,βJ,hJ,hJK,(hJT (subset_closure h0U)).trans hT0,?_,?_,hJT,?_⟩
  · intro z hz
    have hOff:z∉U:=fun he=>(show s<greenPotential d a' z from hz).not_gt
      (connectedComponentIn_subset _ _ he).1
    rw [hJP hOff]
    exact hLE z hz
  · intro u hu w hw
    have hOff:rayPt (fun p=>globalChi d hd p.1 p.2) a' u w∉U:=fun he=>
      (connectedComponentIn_subset _ _ he).2 ⟨u,hu,Or.inl ⟨w,hw,rfl⟩⟩
    rw [hJP hOff]
    exact hLR u hu w hw
  · intro z hz
    rw [hJP hz]
    exact hOutside z hz

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSOverwriteGeometricBundle

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSFixedLimitBundle
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualAKLSOverwriteStabilization GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.ActualAKLSFiniteWeakPseudoConj
open GeneralMultibrot.ActualAKLSCentralOverwriteStep GeneralMultibrot.ActualAKLSFixedCentralLimit
open GeneralMultibrot.ActualAKLSCentralSeamData GeneralMultibrot.ActualAKLSUniformCentralOverwrite
open GeneralMultibrot.ActualAKLSAEEntryDistortion GeneralMultibrot.ActualAKLSNonentryNull
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.ActualAKLSMarkedRayLift
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualAKLSAlignedSharedCharts
open GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualCommonYoccozItinerary
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualKLRingModuli GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualAKLSFixedCentralLimit
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3800000
set_option maxHeartbeats 7000000

/- Exact original declaration: GeneralMultibrot.ActualAKLSFixedCentralLimit.actual_fixed_central_uniform_QC_comparison -/
theorem actual_fixed_central_uniform_QC_comparison {d n m:ℕ}(hd:2≤d)(hm:0<m)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(F:PhaseFamily C)
    (hAligned:∀j w,w∈physicalFullPulledPhases S.base.left j C.x→F.Ha j w=F.Hb j w)
    (hEmpty:interior (filledJuliaSet d C.Ca.a)=∅){K:ℝ}(hK:1≤K)
    (H:ℂ≃ₜℂ){β:NoWanderingDomains.BeltramiCoeff}(hH:NoWanderingDomains.IsQCAnalytic H β)
    (hH0:H 0=0)(hE:ExteriorMark d hd C.Ca.a C.Cb.a (1/(d:ℝ)^m) H)
    (hRay:exactRayMark d hd C.Ca.a C.Cb.a
      (pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))) H):
    let U:=centralPiece hd C.Ca.a (C.Ca.J C.x) 1 m
    let V:=centralPiece hd C.Cb.a (C.Cb.J C.y) 1 m
    H '' U=V→∀(L:closure U≃ₜclosure V)(T:ℂ→ℂ),
      (∀z:closure U,T z=L z)→T 0=0→
      (∀z:closure U,(z:ℂ)∉U→(L z:ℂ)=H z)→
      (∀x∈U,∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic g b∧g=ᶠ[𝓝 x]T)→
      (∀ᵐ z:ℂ,z∈U→DifferentiableAt ℝ T z∧dz T z≠0∧ratio T z≤(K-1)/(K+1))→
      ∃J:ℂ≃ₜℂ,∃bJ:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic J bJ∧bJ.K≤K∧J 0=0∧
        ExteriorMark d hd C.Ca.a C.Cb.a (1/(d:ℝ)^m) J:=by
  classical
  intro U V hMap L T hT hT0 hB hLoc hInner
  let a':=C.Ca.a
  let b':=C.Cb.a
  let x':=C.Ca.J C.x
  let A:=pulledPhases d m (actualLandedPhases d hd a' x')
  let s:ℝ:=1/(d:ℝ)^m
  have hs:0<s:=by dsimp [s];positivity
  have hU:U=connectedComponentIn (puzzleRegion hd a' A s) 0:=rfl
  have hUo:IsOpen U:=(actual_central_piece_jordan hd C.Ca.ha C.hxMod C.hDivA one_pos m).isOpen
  have hVo:IsOpen V:=(actual_central_piece_jordan hd C.Cb.ha C.hyMod C.hDivB one_pos m).isOpen
  have h0U:(0:ℂ)∈U:=(actual_central_piece_base_properties (l:=m) hd C.Ca.ha C.hxMod one_pos).2.2.2.2
  have hA:A.Finite:=pulledPhases_finite hd (actual_fixed_full_portrait_finite hd C.Ca.ha C.hxMod)
  have hUnit:∀u∈A,‖u‖=1:=fun _ hu=>hu.1
  have hLand:∀u∈A,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a' u) (𝓝[>] 0) (𝓝 z):=
    fun _ hu=>pulled_initial_portrait_lands hd C.Ca.ha.1 hu
  obtain ⟨E,hEcomp,hFront,hNull,hFX,hFY⟩:=actual_puzzle_component_compact_seam hd C.Ca.ha.1
    hA hUnit hLand hs 0
  let B:=max K β.K
  have hKB:K≤B:=le_max_left _ _
  have hB1:1≤B:=hK.trans hKB
  have hBmono:(K-1)/(K+1)≤(B-1)/(B+1):=by
    apply (div_le_div_iff₀ (by linarith:0<K+1) (by linarith:0<B+1)).2
    nlinarith
  have hInnerB:∀ᵐ z:ℂ,z∈U→DifferentiableAt ℝ T z∧dz T z≠0∧ratio T z≤(B-1)/(B+1):=
    hInner.mono fun z hz h=>⟨(hz h).1,(hz h).2.1,(hz h).2.2.trans hBmono⟩
  have hOuter:∀ᵐ z:ℂ,z∉closure U→ ratio H z≤(B-1)/(B+1):=
    (local_qc_ae_ratio hH hB1 (le_max_right _ _)).mono fun z hz _=>hz.2.2
  obtain ⟨H₀,β₀,hH₀,hK₀,hIT₀,hOH₀,hMap₀⟩:=actual_uniform_central_QC_overwrite hUo hVo hEcomp.isClosed
    hFront hNull hFX hFY H hH hMap L hB hT hB1 hOuter hInnerB hLoc
  let Good: (ℂ≃ₜℂ)→Prop:=fun G=>
    (∃βG:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic G βG∧βG.K≤B)∧
      G 0=0∧ExteriorMark d hd a' b' s G∧exactRayMark d hd a' b' A G∧EqOn G T (closure U)
  have hGood₀:Good H₀:=by
    refine ⟨⟨β₀,hH₀,hK₀⟩,(hIT₀ (subset_closure h0U)).trans hT0,?_,?_,hIT₀⟩
    · intro z hz
      have hOff:z∉U:=fun he=>hz.not_gt (connectedComponentIn_subset _ _ he).1
      rw [hOH₀ hOff];exact hE z hz
    · intro u hu v hv
      have hOff:rayPt (fun p=>globalChi d hd p.1 p.2) a' u v∉U:=fun he=>
        (connectedComponentIn_subset _ _ he).2 ⟨u,hu,Or.inl ⟨v,hv,rfl⟩⟩
      rw [hOH₀ hOff];exact hRay u hu v hv
  have hNext(G:ℂ≃ₜℂ)(hGood:Good G):∃J:ℂ≃ₜℂ,Good J∧
      ∀z∉U,criticalIter d b' (J z)=G (criticalIter d a' z):=by
    obtain ⟨⟨bG,hG,hGK⟩,hG0,hGE,hGR,hGT⟩:=hGood
    have hBoundary:∀z:closure U,(z:ℂ)∉U→(L z:ℂ)=G z:=fun z _=>
      (hT z).symm.trans (hGT z.2).symm
    obtain ⟨J,bJ,hJ,hJK,hJ0,hJE,hJR,hJT,hStep⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSOverwriteGeometricBundle.actual_central_overwrite_step hd hm
      ha hb hCut C F hAligned G hG hG0 hGE hGR hEcomp.isClosed hNull hFX hFY hB1 hGK
        L T hFront hT hT0 hBoundary hLoc hInnerB
    exact ⟨J,⟨⟨bJ,hJ,hJK⟩,hJ0,hJE,hJR,hJT⟩,hStep⟩
  let State:Type:={J:ℂ≃ₜℂ//Good J}
  let nxt:State→State:=fun G=>⟨(hNext G G.2).choose,(hNext G G.2).choose_spec.1⟩
  let seq:ℕ→State:=fun i=>nxt^[i] ⟨H₀,hGood₀⟩
  let G:ℕ→ℂ≃ₜℂ:=fun i=>seq i
  have hGN(i:ℕ):seq (i+1)=nxt (seq i):=iterate_succ_apply' _ _ _
  have hGQ(i:ℕ):NoWanderingDomains.IsQCGeometric (G i) B:=by
    obtain ⟨bG,hG,hGK⟩:=(seq i).2.1
    exact NoWanderingDomains.isQCGeometric_of_isQCAnalytic hB1 (normInf_bound_of_K_le hB1 hGK) hG
  have hGE(i:ℕ):ExteriorMark d hd a' b' s (G i):=(seq i).2.2.2.1
  have hG0(i:ℕ):G i 0=0:=(seq i).2.2.1
  have hGI(i:ℕ):EqOn (G i) T (closure U):=(seq i).2.2.2.2.2
  have hGStep(i:ℕ):∀z∉U,criticalIter d b' (G (i+1) z)=G i (criticalIter d a' z):=by
    change ∀z∉U,criticalIter d b' ((seq (i+1)).val z)=(seq i).val (criticalIter d a' z)
    rw [hGN]
    exact (hNext (seq i) (seq i).2).choose_spec.2
  obtain ⟨J,bJ,hJ,hJ0,hJE,hJI,hJStep⟩:=actual_fixed_central_QC_limit hd C.Ca.ha.1 C.Cb.ha.1 hEmpty hUnit
    hs hGQ hG0 hGE hGI hGStep
  have hOpen:IsOpen (closure U)ᶜ:=isClosed_closure.isOpen_compl
  have hCover:∀ᵐ z:ℂ,z∈U∪(closure U)ᶜ:=by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hNull] with z hz
    by_cases h:z∈U
    · exact Or.inl h
    · exact Or.inr (fun hzC=>hz (hFront (hUo.frontier_eq.symm ▸ ⟨hzC,h⟩)))
  have hJIn:∀ᵐ z:ℂ,z∈U→ ratio J z≤(K-1)/(K+1):=by
    filter_upwards [hInner] with z hz hzU
    have he:(J:ℂ→ℂ)=ᶠ[𝓝 z]T:=Filter.eventually_of_mem (hUo.mem_nhds hzU)
      (hJI.mono subset_closure)
    rw [actual_ratio_eq_on_eventual_eq he]
    exact (hz hzU).2.2
  have hHigh:DifferentiableOn ℂ J {z:ℂ|s<greenPotential d a' z}:=by
    have hHol: DifferentiableOn ℂ (fun z=>globalChi d hd b' (globalPhi d hd a' z))
        (filledJuliaSet d a')ᶜ:=(actual_exterior_conjugacy d hd C.Ca.ha.1 C.Cb.ha.1).2.1
    refine (hHol.mono (fun z hz h=>?_) ).congr (fun z hz=>actual_exteriorMark_eq_actual hd C.Cb.ha.1 hJE z hz)
    have he:greenPotential d a' z=0:=greenPotential_zero_of_mem_filled hd h
    exact hs.not_ge (le_of_lt (he ▸ hz))
  have hEntry:∀ᵐ z:ℂ,z∈filledJuliaSet d a'→∃j:ℕ,(criticalIter d a')^[j] z∈U:=
    actual_ae_enters_central_puzzle hd C.Ca.ha C.hxMod C.hDivA hEmpty one_pos m
  have hJK:=actual_QC_bound_from_AE_entry hd hJ hJ0 hOpen hCover
    (fun z hz=>hJStep z (fun h=>hz (subset_closure h))) hs hK hJIn hHigh hEntry
  exact ⟨J,bJ,hJ,hJK,hJ0,hJE⟩

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSFixedLimitBundle

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualAKLSAlignedSharedCharts
open GeneralMultibrot.ActualAKLSPhysicalNestData GeneralMultibrot.ActualAKLSClosedFavoriteTower
open GeneralMultibrot.ActualAKLSFavoriteBoundaryChain GeneralMultibrot.ActualAKLSUniformTerminalDiskMaps
open GeneralMultibrot.ActualAKLSBaseFavoriteDiskSeed GeneralMultibrot.ActualAKLSPhysicalDiskComparison
open GeneralMultibrot.ActualAKLSWeakFixedCritical GeneralMultibrot.ActualAKLSClosedFavoriteCoordinates
open GeneralMultibrot.ActualAKLSBlaschkeCollar
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualAKLSCommonBaseSeed GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualKLRingModuli GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualAKLSCanonicalBoundaryLift GeneralMultibrot.ActualAKLSMarkedPuzzleMap
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.ActualAKLSMarkedRayLift
open GeneralMultibrot
open GeneralMultibrot.ActualAKLSFavoriteUniformPhysical GeneralMultibrot.ActualAKLSFixedCentralComparison
open GeneralMultibrot.ActualAKLSPairedFavoriteBounds GeneralMultibrot.ActualAKLSPhysicalNestData
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.ActualAKLSOverwriteStabilization
open GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.RigidityCompactness GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualAKLSFavoriteUniformPhysical
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 6500000

/- Exact original declaration: GeneralMultibrot.ActualAKLSFavoriteUniformPhysical.actual_aligned_recurrent_model_QC_conjugacy -/
theorem actual_aligned_recurrent_model_QC_conjugacy {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(F:PhaseFamily C)
    (hAligned:∀j w,w∈physicalFullPulledPhases S.base.left j C.x→F.Ha j w=F.Hb j w)
    (T:PrincipalState C 1 1)
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) 1 m)
    (hNP:∀j:ℕ,0 < j→∃m:ℕ,criticalOrbit d C.Ca.a j∉centralPiece hd C.Ca.a (C.Ca.J C.x) 1 m)
    (hEmpty:interior (filledJuliaSet d C.Ca.a)=∅):
    ∃H:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic H β∧H 0=0∧
      (∀z:ℂ,H (criticalIter d C.Ca.a z)=criticalIter d C.Cb.a (H z))∧
      (∀z∉filledJuliaSet d C.Ca.a,H z=globalChi d hd C.Cb.a (globalPhi d hd C.Ca.a z))∧
      ∀u:ℂ,‖u‖=1→∀t:ℝ,0<t→
        H (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a u t)=
          rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a u t:=by
  obtain ⟨W,_,_,A,B,hDepthA,hDepthB,hTimes,δ,hδ,i₀,hMod⟩:=
    actual_recurrent_paired_favorite_uniform_moduli hd T hRec hNP
  let N:PhysicalFavoriteNest hd C.Ca.a (C.Ca.J C.x) 1:=
    ⟨fun i=>A.depth (i₀+i),fun i=>A.shield (i₀+i),
      fun i=>A.step (i₀+i)⟩
  let M:PhysicalFavoriteNest hd C.Cb.a (C.Cb.J C.y) 1:=
    ⟨fun i=>B.depth (i₀+i),fun i=>B.shield (i₀+i),
      fun i=>B.step (i₀+i)⟩
  have hD(i:ℕ):N.depth i=M.depth i:=congrFun hDepthB.symm _
  have hT(i:ℕ):(N.step i).t=(M.step i).t:=by
    change (A.step (i₀+i)).t=(B.step (i₀+i)).t
    exact (hTimes _).2
  have hMA(i:ℕ):δ≤physicalMod (centralPiece hd C.Ca.a (C.Ca.J C.x) 1 (N.depth i+1))
    (centralPiece hd C.Ca.a (C.Ca.J C.x) 1 (N.depth i+1+(N.step i).r)):=by
    change δ≤physicalMod (centralPiece hd C.Ca.a (C.Ca.J C.x) 1 (A.depth (i₀+i)+1))
      (centralPiece hd C.Ca.a (C.Ca.J C.x) 1 (A.depth (i₀+i)+1+(A.step (i₀+i)).r))
    exact (hMod _ (by omega)).1
  have hMB(i:ℕ):δ≤physicalMod (centralPiece hd C.Cb.a (C.Cb.J C.y) 1 (M.depth i+1))
    (centralPiece hd C.Cb.a (C.Cb.J C.y) 1 (M.depth i+1+(M.step i).r)):=by
    change δ≤physicalMod (centralPiece hd C.Cb.a (C.Cb.J C.y) 1 (B.depth (i₀+i)+1))
      (centralPiece hd C.Cb.a (C.Cb.J C.y) 1 (B.depth (i₀+i)+1+(B.step (i₀+i)).r))
    exact (hMod _ (by omega)).2
  obtain ⟨K,hK,hComp⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle.actual_uniform_favorite_physical_comparisons hd ha hb hCut C F hAligned
    N M hD hT hδ hMA hMB
  let k(i:ℕ):=N.depth i+1
  let τ(i:ℕ):ℝ:=1/(d:ℝ)^(k i)
  have hAl(i:ℕ):∃J:ℂ≃ₜℂ,∃bJ:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic J bJ∧
      bJ.K≤K∧J 0=0∧ExteriorMark d hd C.Ca.a C.Cb.a (τ i) J:=by
    obtain ⟨H,β,hH,hH0,hE,hRay,hM,L,T,hTL,hT0,hB,hLoc,hAE⟩:=hComp i
    have hUV:centralPiece hd C.Cb.a (C.Cb.J C.y) 1 (M.depth i+1)=
        centralPiece hd C.Cb.a (C.Cb.J C.y) 1 (k i):=by rw [←hD]
    have hMain:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSFixedLimitBundle.actual_fixed_central_uniform_QC_comparison hd (m:=k i) (by dsimp [k];omega)
      ha hb hCut C F hAligned hEmpty hK H hH hH0 hE hRay
    dsimp only at hMain
    rw [←hUV] at hMain
    exact hMain hM L T hTL hT0 hB hLoc hAE
  choose J β hJ hJK hJ0 hJE using hAl
  have hGeo(i:ℕ):NoWanderingDomains.IsQCGeometric (J i) K:=
    NoWanderingDomains.isQCGeometric_of_isQCAnalytic hK (normInf_bound_of_K_le hK (hJK i)) (hJ i)
  have hDL(i:ℕ):i+1≤k i:=by
    induction i with
    | zero=>dsimp [k];omega
    | succ i ih=>
      have h:=(N.step i).depth
      have hP:=(N.step i).hrt
      dsimp [k] at *;omega
  have hki:Tendsto k atTop atTop:=tendsto_atTop_mono (fun i=>le_trans (Nat.le_succ i) (hDL i)) tendsto_id
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hτ:Tendsto τ atTop (𝓝 0):=by
    have h:=tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0≤(d:ℝ)⁻¹ from inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ hdR)
    simpa only [τ,one_div,←inv_pow,Function.comp_def] using h.comp hki
  let B₀:=fun z:ℂ=>globalChi d hd C.Cb.a (globalPhi d hd C.Ca.a z)
  have hB:=actual_exterior_conjugacy d hd C.Ca.ha.1 C.Cb.ha.1
  obtain ⟨φ,H,β₀,hφ,hH,hLim,hMatch⟩:=qc_limit_from_shrinking_green_cutoffs d hd C.Ca.a
    hGeo hB.1 (fun i z hz=>actual_exteriorMark_eq_actual hd C.Cb.ha.1 (hJE i) z hz) hτ
  have hH0:H 0=0:=tendsto_nhds_unique_of_eventuallyEq
    (hLim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (0:ℂ))) tendsto_const_nhds
    (Eventually.of_forall fun i=>hJ0 (φ i))
  have hConj:∀z:ℂ,H (criticalIter d C.Ca.a z)=criticalIter d C.Cb.a (H z):=by
    apply global_conjugacy_from_dense_exterior H.continuous hEmpty
    intro z hz
    have hNext:criticalIter d C.Ca.a z∉filledJuliaSet d C.Ca.a:=fun h=>
      hz (by rw [←preimage_filledJuliaSet hd C.Ca.a];exact h)
    rw [hMatch _ hNext,hMatch _ hz]
    exact hB.2.2.2 z hz
  refine ⟨H,β₀,hH,hH0,hConj,hMatch,?_⟩
  intro u hu t ht
  let χ:=fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2
  have hOff:rayPt χ C.Ca.a u t∉filledJuliaSet d C.Ca.a:=
    ray_not_mem_filledJulia hd (globalChart d hd) C.Ca.ha.1 hu ht
  rw [hMatch _ hOff,ray_phi hd (globalChart d hd) C.Ca.ha.1 hu ht]
  rfl

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle

namespace GeneralMultibrot.FullFiberSpecialized.ActualPairedRelativePuzzleComponents
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualCompactRayGraphPairCriterion
open GeneralMultibrot.ActualCompactPairSide GeneralMultibrot.ActualIntrinsicSameSide
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCommonRayPairOrbitTransfer
open GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualPairedRelativePuzzleComponents
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualPairedRelativePuzzleComponents.actual_paired_relative_pair_components -/
theorem actual_paired_relative_pair_components {d n q m:ℕ} (hd:2≤d) (hq:0<q)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n} {Ca:ModelChart S.base.left} {Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m)
    (hPer:∀u∈actualLandedPhases d hd a x,u^(d^(n*q))=u)
    {i j:M.X} (hij:i≠j) (hStar:M.za i=M.za j) (k l:ℕ):
    criticalOrbit d Ca.a l∈connectedComponentIn (pairCompact hd Ca.a (M.qa i) (M.qa j) (Ca.J (M.za i)))ᶜ
      (criticalOrbit d Ca.a k)↔
    criticalOrbit d Cb.a l∈connectedComponentIn (pairCompact hd Cb.a (M.qb i) (M.qb j) (Cb.J (M.zb i)))ᶜ
      (criticalOrbit d Cb.a k):=by
  have hStarB: M.zb i=M.zb j:=(M.stars i j).1 hStar
  have hU(i:M.X):(i:ℂ)∈eventualPhaseSet d (n*m) (n*q):=by
    have he:(i:ℂ)∈physicalFullPulledPhases S.base.left m x:=M.Xleft ▸ i.2
    obtain ⟨u,hu,hwN,hwP,_⟩:=mem_iUnion₂.1 he
    exact ⟨hwN,by rw [hwP,hPer u hu]⟩
  obtain ⟨A,B,hAB,hB1,hAi,hBj⟩:=distinct_phases_ordered_angles (M.unit i) (M.unit j)
    (fun he=>hij (Subtype.ext he))
  obtain ⟨P,Q,hPQ,hQ1,hPi,hQj⟩:=distinct_phases_ordered_angles (M.qaUnit i) (M.qaUnit j)
    (fun he=>hij (M.qaInj he))
  obtain ⟨P',Q',hPQ',hQ1',hPi',hQj'⟩:=distinct_phases_ordered_angles (M.qbUnit i) (M.qbUnit j)
    (fun he=>hij (M.qbInj he))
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
  have hP:P∈landingAngles d hd Ca.a (Ca.J (M.za i)):=by
    change Tendsto (rayPt _ Ca.a (phaseAngle P)) _ _
    rw [hPi];exact M.qaLand i
  have hQ:Q∈landingAngles d hd Ca.a (Ca.J (M.za i)):=by
    change Tendsto (rayPt _ Ca.a (phaseAngle Q)) _ _
    rw [hQj,hStar];exact M.qaLand j
  have hP':P'∈landingAngles d hd Cb.a (Cb.J (M.zb i)):=by
    change Tendsto (rayPt _ Cb.a (phaseAngle P')) _ _
    rw [hPi'];exact M.qbLand i
  have hQ':Q'∈landingAngles d hd Cb.a (Cb.J (M.zb i)):=by
    change Tendsto (rayPt _ Cb.a (phaseAngle Q')) _ _
    rw [hQj',hStarB];exact M.qbLand j
  have hAP:Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (physicalStrip hd a (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle P)):=by
    simp only [physicalStrip_eq_angle_ray,hAi,hPi];exact M.qaLim i
  have hBQ:Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (physicalStrip hd a (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle Q)):=by
    simp only [physicalStrip_eq_angle_ray,hBj,hQj];exact M.qaLim j
  have hAP':Tendsto (fun t=>globalPhi d hd Cb.a (Cb.J (physicalStrip hd b (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle P')):=by
    simp only [physicalStrip_eq_angle_ray,hAi,hPi'];exact M.qbLim i
  have hBQ':Tendsto (fun t=>globalPhi d hd Cb.a (Cb.J (physicalStrip hd b (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle Q')):=by
    simp only [physicalStrip_eq_angle_ray,hBj,hQj'];exact M.qbLim j
  let fa:ℕ→ℂ:=fun r=>((criticalIter d a)^[n])^[r] 0
  let fb:ℕ→ℂ:=fun r=>((criticalIter d b)^[n])^[r] 0
  have hfaK(r:ℕ):fa r∈littleFill S.base.left.L:=
    (show MapsTo ((criticalIter d a)^[n]) (littleFill S.base.left.L) (littleFill S.base.left.L)
      from fun z hz=>littleFill_return_invariant S.base.left.L hz).iterate r S.base.left.h0
  have hfbK(r:ℕ):fb r∈littleFill S.base.right.L:=
    (show MapsTo ((criticalIter d b)^[n]) (littleFill S.base.right.L) (littleFill S.base.right.L)
      from fun z hz=>littleFill_return_invariant S.base.right.L hz).iterate r S.base.right.h0
  have hfaNe(r:ℕ):fa r≠M.za i:=by simpa only [fa,←iterate_mul,criticalOrbit] using M.awayA i (n*r)
  have hfbNe(r:ℕ):fb r≠M.zb i:=by simpa only [fb,←iterate_mul,criticalOrbit] using M.awayB i (n*r)
  have hJFa(r:ℕ):Ca.J (fa r)=criticalOrbit d Ca.a r:=actual_chart_critical_orbit S.base.left Ca r
  have hJFb(r:ℕ):Cb.J (fb r)=criticalOrbit d Cb.a r:=actual_chart_critical_orbit S.base.right Cb r
  have hJaNe(r:ℕ):criticalOrbit d Ca.a r≠Ca.J (M.za i):=by
    rw [←hJFa]
    intro he
    have hSub:littleFill S.base.left.L⊆S.base.left.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
    exact hfaNe r (Ca.Ji (hSub (hfaK r)) (hSub (M.zaK i)) he)
  have hJbNe(r:ℕ):criticalOrbit d Cb.a r≠Cb.J (M.zb i):=by
    rw [←hJFb]
    intro he
    have hSub:littleFill S.base.right.L⊆S.base.right.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.right.L.closureIn)
    exact hfbNe r (Cb.Ji (hSub (hfbK r)) (hSub (M.zbK i)) he)
  have hAmodel:=actual_intrinsic_same_side_iff hd S.base.hn ha S.base.left Ca (M.zaK i) (hfaK k) (hfaK l)
    (hfaNe k) (hfaNe l) hAB hB1 hPQ hQ1 hA hB hP hQ hAP hBQ
  have hBmodel:=actual_intrinsic_same_side_iff hd S.base.hn hb S.base.right Cb (M.zbK i) (hfbK k) (hfbK l)
    (hfbNe k) (hfbNe l) hAB hB1 hPQ' hQ1' hA' hB' hP' hQ' hAP' hBQ'
  have hAphase:phaseAngle A∈eventualPhaseSet d (n*m) (n*q):=hAi.symm ▸ hU i
  have hBphase:phaseAngle B∈eventualPhaseSet d (n*m) (n*q):=hBj.symm ▸ hU j
  have hSide(r:ℕ):fa r∈gapSector hd a (M.za i) A B↔fb r∈gapSector hd b (M.zb i) A B:=
    GeneralMultibrot.FullFiberSpecialized.ActualCommonRayPairOrbitTransfer.actual_shared_ray_pair_returnOrbit_side hd (Nat.mul_pos S.base.hn hq) ha hb hCut hAB hB1 hA hB hA' hB' hAphase hBphase n r
  rw [hJFa k,hJFa l] at hAmodel
  rw [hJFb k,hJFb l] at hBmodel
  have hLeft:=actual_compact_pair_same_side_iff hd Ca.ha.1 hPQ hQ1 hP hQ
    (criticalOrbit_in_filled_of_connected hd Ca.ha.1 k) (criticalOrbit_in_filled_of_connected hd Ca.ha.1 l) (hJaNe k) (hJaNe l)
  have hRight:=actual_compact_pair_same_side_iff hd Cb.ha.1 hPQ' hQ1' hP' hQ'
    (criticalOrbit_in_filled_of_connected hd Cb.ha.1 k) (criticalOrbit_in_filled_of_connected hd Cb.ha.1 l) (hJbNe k) (hJbNe l)
  rw [hPi,hQj] at hLeft
  rw [hPi',hQj'] at hRight
  exact hLeft.trans (hAmodel.symm.trans ((by rw [hSide k,hSide l] :
    (fa k∈gapSector hd a (M.za i) A B↔fa l∈gapSector hd a (M.za i) A B)↔
    (fb k∈gapSector hd b (M.zb i) A B↔fb l∈gapSector hd b (M.zb i) A B)).trans
      (hBmodel.trans hRight.symm)))

end GeneralMultibrot.FullFiberSpecialized.ActualPairedRelativePuzzleComponents

namespace GeneralMultibrot.FullFiberSpecialized.ActualPairedRelativePuzzleComponents
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualCompactRayGraphPairCriterion
open GeneralMultibrot.ActualCompactPairSide GeneralMultibrot.ActualIntrinsicSameSide
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCommonRayPairOrbitTransfer
open GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualPairedRelativePuzzleComponents
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualPairedRelativePuzzleComponents.actual_paired_relative_graph_components -/
theorem actual_paired_relative_graph_components {d n q m:ℕ} (hd:2≤d) (hq:0<q)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n} {Ca:ModelChart S.base.left} {Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m)
    (hPer:∀u∈actualLandedPhases d hd a x,u^(d^(n*q))=u)
    (hX:M.X.Nonempty) (k l:ℕ):
    criticalOrbit d Ca.a l∈connectedComponentIn
      (finiteCompactGraph hd Ca.a M.qa (Ca.J∘M.za))ᶜ (criticalOrbit d Ca.a k)↔
    criticalOrbit d Cb.a l∈connectedComponentIn
      (finiteCompactGraph hd Cb.a M.qb (Cb.J∘M.zb))ᶜ (criticalOrbit d Cb.a k):=by
  classical
  haveI:Fintype M.X:=M.Fin.fintype
  let chooseAt(p:ℂ):M.X:=if h:∃i:M.X,M.za i=p then Classical.choose h else ⟨Classical.choose hX,Classical.choose_spec hX⟩
  let base(i:M.X):M.X:=chooseAt (M.za i)
  have hBase(i:M.X):M.za (base i)=M.za i:=by
    have h:∃j:M.X,M.za j=M.za i:=⟨i,rfl⟩
    simp only [base,chooseAt,dif_pos h]
    exact Classical.choose_spec h
  have hEq(i j:M.X)(h:M.za i=M.za j):base i=base j:=congrArg chooseAt h
  let s:Finset M.X:=Finset.univ.filter (fun i=>i≠base i)
  have hCover(i:M.X):i∈s∨∃j∈s,base j=i:=by
    by_cases he:i=base i
    · obtain ⟨j,hji,hj⟩:=M.two i
      have hB:base j=i:=(hEq j i hj).trans he.symm
      have hjs:j∈s:=by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,hB];exact hji
      exact Or.inr ⟨j,hjs,hB⟩
    · exact Or.inl (by simp [s,he])
  have hs:s.Nonempty:=by
    obtain ⟨u,hu⟩:=hX
    rcases hCover ⟨u,hu⟩ with h|⟨j,hj,_⟩
    · exact ⟨_,h⟩
    · exact ⟨j,hj⟩
  have hBaseB(i:M.X):M.zb (base i)=M.zb i:=(M.stars (base i) i).1 (hBase i)
  have hSubA:littleFill S.base.left.L⊆S.base.left.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
  have hSubB:littleFill S.base.right.L⊆S.base.right.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.right.L.closureIn)
  have hGA:=actual_compact_graph_same_component_iff hd Ca.ha.1 M.qa (Ca.J∘M.za) M.qaUnit M.qaInj M.qaLand
    base (fun i=>congrArg Ca.J (hBase i))
    (fun i j h=>hEq i j (Ca.Ji (hSubA (M.zaK i)) (hSubA (M.zaK j)) h)) s hs hCover
    (a:=criticalOrbit d Ca.a k) (b:=criticalOrbit d Ca.a l)
  have hGB:=actual_compact_graph_same_component_iff hd Cb.ha.1 M.qb (Cb.J∘M.zb) M.qbUnit M.qbInj M.qbLand
    base (fun i=>congrArg Cb.J (hBaseB i))
    (fun i j h=>hEq i j ((M.stars i j).2 (Cb.Ji (hSubB (M.zbK i)) (hSubB (M.zbK j)) h))) s hs hCover
    (a:=criticalOrbit d Cb.a k) (b:=criticalOrbit d Cb.a l)
  rw [hGA,hGB]
  constructor
  · intro h i hi
    have hNe:i≠base i:=(Finset.mem_filter.1 hi).2
    exact (GeneralMultibrot.FullFiberSpecialized.ActualPairedRelativePuzzleComponents.actual_paired_relative_pair_components hd hq ha hb hCut M hPer hNe (hBase i).symm k l).1 (h i hi)
  · intro h i hi
    have hNe:i≠base i:=(Finset.mem_filter.1 hi).2
    exact (GeneralMultibrot.FullFiberSpecialized.ActualPairedRelativePuzzleComponents.actual_paired_relative_pair_components hd hq ha hb hCut M hPer hNe (hBase i).symm k l).2 (h i hi)

end GeneralMultibrot.FullFiberSpecialized.ActualPairedRelativePuzzleComponents

namespace GeneralMultibrot.FullFiberSpecialized.ActualRelativeSlitGraph
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualCompactRayGraphPairCriterion GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness GeneralMultibrot.ActualPuzzleHeightIndependence
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualPairedRelativePuzzleComponents
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualRelativeSlitGraph
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3200000

/- Exact original declaration: GeneralMultibrot.ActualRelativeSlitGraph.actual_paired_relative_slit_components -/
theorem actual_paired_relative_slit_components {d n q m:ℕ} (hd:2≤d) (hq:0<q)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n} {Ca:ModelChart S.base.left} {Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m)
    (hPer:∀u∈actualLandedPhases d hd a x,u^(d^(n*q))=u)
    (hX:M.X.Nonempty) (k l:ℕ):
    criticalOrbit d Ca.a l∈connectedComponentIn (puzzleRegion hd Ca.a
      (pulledPhases d m (actualLandedPhases d hd Ca.a (Ca.J x))) 1) (criticalOrbit d Ca.a k)↔
    criticalOrbit d Cb.a l∈connectedComponentIn (puzzleRegion hd Cb.a
      (pulledPhases d m (actualLandedPhases d hd Cb.a (Cb.J y))) 1) (criticalOrbit d Cb.a k):=by
  have hKVa:littleFill S.base.left.L⊆S.base.left.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
  have hKVb:littleFill S.base.right.L⊆S.base.right.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.right.L.closureIn)
  have hAo(i:M.X):criticalOrbit d Ca.a k≠Ca.J (M.za i):=by
    rw [←actual_chart_critical_orbit S.base.left Ca k]
    intro he
    have hz:((criticalIter d a)^[n])^[k] 0∈littleFill S.base.left.L:=
      (show MapsTo ((criticalIter d a)^[n]) (littleFill S.base.left.L) (littleFill S.base.left.L)
        from fun z hz=>littleFill_return_invariant S.base.left.L hz).iterate k S.base.left.h0
    have he':((criticalIter d a)^[n])^[k] 0=M.za i:=Ca.Ji (hKVa hz) (hKVa (M.zaK i)) he
    exact M.awayA i (n*k) (by rw [criticalOrbit,iterate_mul];exact he')
  have hBo(i:M.X):criticalOrbit d Cb.a k≠Cb.J (M.zb i):=by
    rw [←actual_chart_critical_orbit S.base.right Cb k]
    intro he
    have hz:((criticalIter d b)^[n])^[k] 0∈littleFill S.base.right.L:=
      (show MapsTo ((criticalIter d b)^[n]) (littleFill S.base.right.L) (littleFill S.base.right.L)
        from fun z hz=>littleFill_return_invariant S.base.right.L hz).iterate k S.base.right.h0
    have he':((criticalIter d b)^[n])^[k] 0=M.zb i:=Cb.Ji (hKVb hz) (hKVb (M.zbK i)) he
    exact M.awayB i (n*k) (by rw [criticalOrbit,iterate_mul];exact he')
  have hAeq:=actual_compact_graph_component_eq_slit hd Ca.ha.1 M.qa (Ca.J∘M.za) M.qaUnit M.qaLand
    (criticalOrbit_in_filled_of_connected hd Ca.ha.1 k) hAo
  have hBeq:=actual_compact_graph_component_eq_slit hd Cb.ha.1 M.qb (Cb.J∘M.zb) M.qbUnit M.qbLand
    (criticalOrbit_in_filled_of_connected hd Cb.ha.1 k) hBo
  rw [M.qaRange] at hAeq
  rw [M.qbRange] at hBeq
  rw [←hAeq,←hBeq]
  exact GeneralMultibrot.FullFiberSpecialized.ActualPairedRelativePuzzleComponents.actual_paired_relative_graph_components hd hq ha hb hCut M hPer hX k l

end GeneralMultibrot.FullFiberSpecialized.ActualRelativeSlitGraph

namespace GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeChartSelection
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCommonInitialPortrait GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualHybridChildSurvivorCharacterization
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualIntrinsicDividerCharacteristic GeneralMultibrot.ActualHybridIntrinsicDivider
open GeneralMultibrot.ActualLiftSatelliteModelSurvivors GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualPairedSatelliteLift GeneralMultibrot.ActualSuppliedChartCommonCharacteristic
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualRelativeSlitGraph
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRelativeProtectedMarkPiece GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualSharedRelativeChartSelection.actual_shared_relative_puzzle_marking -/
theorem actual_shared_relative_puzzle_marking {d n:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts S) (m:ℕ):
    ∃M:PairedPuzzleMarking S C.Ca C.Cb C.x C.y m,M.X.Nonempty:=by
  obtain ⟨M⟩:=GeneralMultibrot.FullFiberSpecialized.ActualPairedRelativePuzzleMarking.actual_complete_relative_puzzle_marking hd (by have := C.hq;omega:0<C.q) ha hb hCut S C.Ca C.Cb
    C.hxK C.hyK C.hxP C.hyP C.hΘ C.hPer C.hTwo C.Ha C.Hb C.hBijA C.hBijB C.hLimA C.hLimB m
  obtain ⟨u,hu,v,hv,hne⟩:=C.hTwo
  have hFx:(criticalIter d a)^[n] C.x=C.x:=C.hxP.periodic.2
  have hRetx(j:ℕ):((criticalIter d a)^[n])^[j] C.x=C.x:=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [iterate_succ_apply',ih,hFx]
  have hPow:u^(d^(n*m))∈actualLandedPhases d hd a C.x:=by
    refine ⟨by simp [norm_pow,hu.1],?_⟩
    have e:=image_ray_lands hd (globalChart d hd) ha.1 hu.1 (n*m) hu.2
    have he:orbitPoint d a C.x (n*m)=C.x:=by rw [orbitPoint,iterate_mul];exact hRetx m
    rwa [he] at e
  have huX:u∈physicalFullPulledPhases S.base.left m C.x:=mem_iUnion₂.mpr
    ⟨u^(d^(n*m)),hPow,hu.1,rfl,C.x,C.hxK,hRetx m,hu.2⟩
  exact ⟨M,u,M.Xleft.symm ▸ huX⟩

end GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeChartSelection

namespace GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeChartSelection
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCommonInitialPortrait GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualHybridChildSurvivorCharacterization
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualIntrinsicDividerCharacteristic GeneralMultibrot.ActualHybridIntrinsicDivider
open GeneralMultibrot.ActualLiftSatelliteModelSurvivors GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualPairedSatelliteLift GeneralMultibrot.ActualSuppliedChartCommonCharacteristic
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualRelativeSlitGraph
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRelativeProtectedMarkPiece GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualSharedRelativeChartSelection.actual_shared_relative_chart_tableau -/
theorem actual_shared_relative_chart_tableau {d n:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts S) (m i j:ℕ) {R R':ℝ} (hR:0<R) (hR':0<R'):
    criticalOrbit d C.Ca.a j∈connectedComponentIn (puzzleRegion hd C.Ca.a
      (pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))) R) (criticalOrbit d C.Ca.a i)↔
    criticalOrbit d C.Cb.a j∈connectedComponentIn (puzzleRegion hd C.Cb.a
      (pulledPhases d m (actualLandedPhases d hd C.Cb.a (C.Cb.J C.y))) R') (criticalOrbit d C.Cb.a i):=by
  obtain ⟨M,hM⟩:=GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeChartSelection.actual_shared_relative_puzzle_marking hd ha hb hCut C m
  exact (actual_normalized_critical_puzzle_height hd C.Ca.ha C.hxMod m i j hR one_pos).trans
    ((GeneralMultibrot.FullFiberSpecialized.ActualRelativeSlitGraph.actual_paired_relative_slit_components hd (by have := C.hq;omega:0<C.q) ha hb hCut M C.hPer hM i j).trans
    (actual_normalized_critical_puzzle_height hd C.Cb.ha C.hyMod m i j one_pos hR'))

end GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeChartSelection

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualAKLSAlignedSharedCharts
open GeneralMultibrot.ActualAKLSPhysicalNestData GeneralMultibrot.ActualAKLSClosedFavoriteTower
open GeneralMultibrot.ActualAKLSFavoriteBoundaryChain GeneralMultibrot.ActualAKLSUniformTerminalDiskMaps
open GeneralMultibrot.ActualAKLSBaseFavoriteDiskSeed GeneralMultibrot.ActualAKLSPhysicalDiskComparison
open GeneralMultibrot.ActualAKLSWeakFixedCritical GeneralMultibrot.ActualAKLSClosedFavoriteCoordinates
open GeneralMultibrot.ActualAKLSBlaschkeCollar
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualAKLSCommonBaseSeed GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualKLRingModuli GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualAKLSCanonicalBoundaryLift GeneralMultibrot.ActualAKLSMarkedPuzzleMap
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.ActualAKLSMarkedRayLift
open GeneralMultibrot
open GeneralMultibrot.ActualAKLSFavoriteUniformPhysical GeneralMultibrot.ActualAKLSFixedCentralComparison
open GeneralMultibrot.ActualAKLSPairedFavoriteBounds GeneralMultibrot.ActualAKLSPhysicalNestData
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.ActualAKLSOverwriteStabilization
open GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.RigidityCompactness GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot GeneralMultibrot.ActualAKLSRecurrentModelConjugacy
open GeneralMultibrot.ActualAKLSRotatePuzzle GeneralMultibrot.ActualAKLSAlignedSharedCharts
open GeneralMultibrot.ActualAKLSPhaseRotationRigidity GeneralMultibrot.ActualAKLSModelRotation
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualPrimitiveTableauCensus GeneralMultibrot.ActualPairedPrimitiveNest
open GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSFavoriteUniformPhysical
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 6500000
set_option maxHeartbeats 6000000

/- Exact original declaration: GeneralMultibrot.ActualAKLSFavoriteUniformPhysical.actual_recurrent_model_QC_with_original_labels -/
theorem actual_recurrent_model_QC_with_original_labels {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hA:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)(hB:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hαInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hβInf:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (W:ℕ→PrincipalState C 1 1)(hNext:∀i,PrincipalNext (W i) (W (i+1)))
    (hGrowth:∀i,(W 0).1+2*i≤(W i).1)
    (hEmpty:interior (filledJuliaSet d C.Ca.a)=∅):
    ∃P:PhaseFamily C,∃ζ:ℂ,‖ζ‖=1∧ζ^(d-1)=1∧
      (∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Hb m w=ζ*P.Ha m w)∧
      ∃M:ℂ→ℂ,∃bM:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic M bM∧M 0=0∧
        (∀z:ℂ,M (criticalIter d C.Ca.a z)=criticalIter d C.Cb.a (M z))∧
        ∀u:ℂ,‖u‖=1→∀t:ℝ,0<t→
          M (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a u t)=
            rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (ζ*u) t:=by
  obtain ⟨hRec,hNP⟩:=actual_infinite_principal_tableau_recurrent_nonperiodic hd W hNext hGrowth
  obtain ⟨P⟩:=actual_phase_family_exists hd ha hb C
  obtain ⟨ζ,hζN,hζ,hLabels⟩:=actual_all_depth_model_phase_rotation hd ha hb C P hA.1.1 hB.1.1
    hα hβ hαInf hβInf
  obtain ⟨D,Q,hDa,hDb,hDJ,hDx,hDy,hDq,hAligned⟩:=actual_phase_aligned_shared_models hd ha hb C P hζ hLabels hB.1.1
  have hζ0:ζ≠0:=norm_ne_zero_iff.1 (hζN.trans_ne one_ne_zero)
  have hInv:(ζ⁻¹)^(d-1)=1:=by rw [inv_pow,hζ,inv_one]
  let r:ℕ:=(W 0).1
  have hAvoidA:Disjoint (closure (centralPiece hd D.Ca.a (D.Ca.J D.x) 1 (r+1)))
      (completeRaySet hd D.Ca.a (pulledPhases d r (actualLandedPhases d hd D.Ca.a (D.Ca.J D.x)))):=by
    rw [hDa,hDx];exact (W 0).2.avoidA
  have hAvoidB:Disjoint (closure (centralPiece hd D.Cb.a (D.Cb.J D.y) 1 (r+1)))
      (completeRaySet hd D.Cb.a (pulledPhases d r (actualLandedPhases d hd D.Cb.a (D.Cb.J D.y)))):=by
    rw [hDb,hDy,hDJ]
    exact actual_rotated_central_shield hd hInv C.Cb.ha C.hyMod one_pos (W 0).2.avoidB
  let T:PrincipalState D 1 1:=⟨r,⟨D.Ca.ha,D.Cb.ha,D.hxMod,D.hyMod,one_pos,one_pos,
    fun m i j=>GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeChartSelection.actual_shared_relative_chart_tableau hd ha hb hCut D m i j (by positivity) (by positivity),
      hAvoidA,hAvoidB⟩⟩
  have hRecD(m:ℕ):∃j:ℕ,0<j∧criticalOrbit d D.Ca.a j∈centralPiece hd D.Ca.a (D.Ca.J D.x) 1 m:=by
    rw [hDa,hDx]
    obtain ⟨j,hj,hjA,_⟩:=hRec m
    exact ⟨j,hj,hjA⟩
  have hNPD(j:ℕ)(hj:0<j):∃m:ℕ,criticalOrbit d D.Ca.a j∉centralPiece hd D.Ca.a (D.Ca.J D.x) 1 m:=by
    rw [hDa,hDx]
    obtain ⟨m,hm,_⟩:=hNP j hj
    exact ⟨m,hm⟩
  obtain ⟨J,bJ,hJ,hJ0,hConj,hExt,hRays⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle.actual_aligned_recurrent_model_QC_conjugacy hd ha hb hCut D Q hAligned T
    hRecD hNPD (by rw [hDa];exact hEmpty)
  obtain ⟨bR,hR⟩:=qc_affine hζ0 0
  let M:ℂ→ℂ:=fun z=>ζ*J z
  obtain ⟨bM,hM⟩:=qc_comp hR hJ
  have hM':NoWanderingDomains.IsQCAnalytic M bM:=by
    have he:((fun z:ℂ=>ζ*z+0) ∘ (J:ℂ→ℂ))=M:=by funext z;simp [M,Function.comp_def]
    rw [he] at hM
    exact hM
  have hC:ζ*D.Cb.a=C.Cb.a:=by rw [hDb,←mul_assoc,mul_inv_cancel₀ hζ0,one_mul]
  refine ⟨P,ζ,hζN,hζ,hLabels,M,bM,hM',by simp [M,hJ0],?_,?_⟩
  · intro z
    change ζ*J (criticalIter d C.Ca.a z)=criticalIter d C.Cb.a (ζ*J z)
    rw [←hC]
    change ζ*J (criticalIter d C.Ca.a z)=(ζ*J z)^d+ζ*D.Cb.a
    rw [rotation_step (by omega:d≥1) hζ]
    have he:=hConj z
    rw [hDa] at he
    exact congrArg (fun w:ℂ=>ζ*w) he
  · intro u hu t ht
    have h:=hRays u hu t ht
    rw [hDa] at h
    change ζ*J (rayPt _ C.Ca.a u t)=rayPt _ C.Cb.a (ζ*u) t
    rw [h,←hC]
    exact (actual_model_ray_rotation hd hζ D.Cb.ha.1 hu ht).symm

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualAKLSAlignedSharedCharts
open GeneralMultibrot.ActualAKLSPhysicalNestData GeneralMultibrot.ActualAKLSClosedFavoriteTower
open GeneralMultibrot.ActualAKLSFavoriteBoundaryChain GeneralMultibrot.ActualAKLSUniformTerminalDiskMaps
open GeneralMultibrot.ActualAKLSBaseFavoriteDiskSeed GeneralMultibrot.ActualAKLSPhysicalDiskComparison
open GeneralMultibrot.ActualAKLSWeakFixedCritical GeneralMultibrot.ActualAKLSClosedFavoriteCoordinates
open GeneralMultibrot.ActualAKLSBlaschkeCollar
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualAKLSCommonBaseSeed GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualKLRingModuli GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualAKLSCanonicalBoundaryLift GeneralMultibrot.ActualAKLSMarkedPuzzleMap
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.ActualAKLSMarkedRayLift
open GeneralMultibrot
open GeneralMultibrot.ActualAKLSFavoriteUniformPhysical GeneralMultibrot.ActualAKLSFixedCentralComparison
open GeneralMultibrot.ActualAKLSPairedFavoriteBounds GeneralMultibrot.ActualAKLSPhysicalNestData
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.ActualAKLSOverwriteStabilization
open GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.RigidityCompactness GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot GeneralMultibrot.ActualAKLSRecurrentModelConjugacy
open GeneralMultibrot.ActualAKLSRotatePuzzle GeneralMultibrot.ActualAKLSAlignedSharedCharts
open GeneralMultibrot.ActualAKLSPhaseRotationRigidity GeneralMultibrot.ActualAKLSModelRotation
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualPrimitiveTableauCensus GeneralMultibrot.ActualPairedPrimitiveNest
open GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSRecurrentModelOriginalLabels GeneralMultibrot.ActualAKLSPeriodOneIdentity
open GeneralMultibrot.ActualAKLSNoPeriodicFatou GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.RigidityCompactness GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
open GeneralMultibrot.ActualAKLSFavoriteUniformPhysical
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 6500000
set_option maxHeartbeats 6000000
set_option maxHeartbeats 4500000

/- Exact original declaration: GeneralMultibrot.ActualAKLSFavoriteUniformPhysical.actual_recurrent_identity_parameter_rigidity -/
theorem actual_recurrent_identity_parameter_rigidity {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (haB:a∈frontier (multibrotSet d))
    {S:StrongPairedReturn d hd a b 1}(C:SharedRelativeCharts S)
    (hA:C.Ca.a=a)(hB:C.Cb.a=b)(hJA:C.Ca.J=id)(hJB:C.Cb.J=id)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hAQC:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)(hBQC:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hαInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hβInf:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (W:ℕ→PrincipalState C 1 1)(hNext:∀i,PrincipalNext (W i) (W (i+1)))
    (hGrowth:∀i,(W 0).1+2*i≤(W i).1):a=b:=by
  have hEmpty:interior (filledJuliaSet d C.Ca.a)=∅:=by rw [hA];exact actual_repellingInfinite_boundary_no_interior hd ha haB
  obtain ⟨P,ζ,hζN,hζ,hLabels,M,bM,hM,hM0,hMC,hRay⟩:=
    GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle.actual_recurrent_model_QC_with_original_labels hd ha hb hCut C hAQC hBQC
      hα hβ hαInf hβInf W hNext hGrowth hEmpty
  have hζ1:=actual_identity_model_phase_rotation_one hd C P hA hB hJA hJB hLabels
  have hR:∀u:ℂ,‖u‖=1→∀t:ℝ,0<t→M (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t:=by
    simpa only [hA,hB,hζ1,one_mul] using hRay
  have hConj:∀z:ℂ,M (criticalIter d a z)=criticalIter d b (M z):=by
    simpa only [hA,hB] using hMC
  let H:=hM.1.1.homeomorph M
  have hQC:NoWanderingDomains.IsQCAnalytic H bM:=hM
  let B:=fun z:ℂ=>globalChi d hd b (globalPhi d hd a z)
  have hMatch:EqOn H B (filledJuliaSet d a)ᶜ:=by
    intro z hz
    have hG:=greenPotential_pos_of_not_mem_filled hd hz
    obtain ⟨u,hu,hzR⟩:=exists_actual_ray_of_positive_green hd ha.1 hG
    change M z=B z
    rw [←hzR,hR _ hu _ hG,show B (rayPt (fun p=>globalChi d hd p.1 p.2) a u (greenPotential d a z))=
      globalChi d hd b (globalPhi d hd a (rayPt (fun p=>globalChi d hd p.1 p.2) a u (greenPotential d a z))) from rfl,
      ray_phi hd (globalChart d hd) ha.1 hu hG]
    rfl
  have hB:=actual_exterior_conjugacy d hd ha.1 hb.1
  have hHol:DifferentiableOn ℂ H (filledJuliaSet d a)ᶜ:=hB.2.1.congr hMatch
  have hFar:∀ᶠ z:ℂ in cobounded ℂ,z∉filledJuliaSet d a:=
    Bornology.isBounded_def.mp (isCompact_filledJuliaSet hd a).isBounded
  have hNorm:Tendsto (fun z:ℂ=>H z-z) (cobounded ℂ) (𝓝 0):=
    hB.2.2.1.congr' (hFar.mono fun z hz=>by
      change B z-z=H z-z
      rw [hMatch hz])
  exact analytic_qc_conjugacy_rigidity d hd haB hQC hHol hNorm hConj

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualAKLSAlignedSharedCharts
open GeneralMultibrot.ActualAKLSPhysicalNestData GeneralMultibrot.ActualAKLSClosedFavoriteTower
open GeneralMultibrot.ActualAKLSFavoriteBoundaryChain GeneralMultibrot.ActualAKLSUniformTerminalDiskMaps
open GeneralMultibrot.ActualAKLSBaseFavoriteDiskSeed GeneralMultibrot.ActualAKLSPhysicalDiskComparison
open GeneralMultibrot.ActualAKLSWeakFixedCritical GeneralMultibrot.ActualAKLSClosedFavoriteCoordinates
open GeneralMultibrot.ActualAKLSBlaschkeCollar
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualAKLSCommonBaseSeed GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualKLRingModuli GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualAKLSCanonicalBoundaryLift GeneralMultibrot.ActualAKLSMarkedPuzzleMap
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.ActualAKLSMarkedRayLift
open GeneralMultibrot
open GeneralMultibrot.ActualAKLSFavoriteUniformPhysical GeneralMultibrot.ActualAKLSFixedCentralComparison
open GeneralMultibrot.ActualAKLSPairedFavoriteBounds GeneralMultibrot.ActualAKLSPhysicalNestData
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.ActualAKLSOverwriteStabilization
open GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.RigidityCompactness GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot GeneralMultibrot.ActualAKLSRecurrentModelConjugacy
open GeneralMultibrot.ActualAKLSRotatePuzzle GeneralMultibrot.ActualAKLSAlignedSharedCharts
open GeneralMultibrot.ActualAKLSPhaseRotationRigidity GeneralMultibrot.ActualAKLSModelRotation
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualPrimitiveTableauCensus GeneralMultibrot.ActualPairedPrimitiveNest
open GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSRecurrentModelOriginalLabels GeneralMultibrot.ActualAKLSPeriodOneIdentity
open GeneralMultibrot.ActualAKLSNoPeriodicFatou GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.RigidityCompactness GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
open Set Filter Topology Metric Function Bornology
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualAKLSIdentityDividingCensus GeneralMultibrot.ActualAKLSRecurrentIdentityRigidity
open GeneralMultibrot.ActualAKLSFavoriteUniformPhysical
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 6500000
set_option maxHeartbeats 6000000
set_option maxHeartbeats 4500000
set_option maxHeartbeats 2000000

/- Exact original declaration: GeneralMultibrot.ActualAKLSFavoriteUniformPhysical.actual_recurrent_initial_mixed_state_parameter_rigidity -/
theorem actual_recurrent_initial_mixed_state_parameter_rigidity {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (haB:a∈frontier (multibrotSet d))
    (A:MixedState d hd a b)(hPeriod:A.1=1)
    (hFillA:littleFill A.2.base.left.L=filledJuliaSet d a)
    (hFillB:littleFill A.2.base.right.L=filledJuliaSet d b)
    (C:SharedRelativeCharts A.2)(hMain:MainIdentity A C)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hAQC:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)(hBQC:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hαInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hβInf:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (W:ℕ→PrincipalState C 1 1)(hNext:∀i,PrincipalNext (W i) (W (i+1)))
    (hGrowth:∀i,(W 0).1+2*i≤(W i).1):a=b:=by
  rcases A with ⟨p,S⟩
  change p=1 at hPeriod
  subst p
  obtain ⟨hA,hB,hJA,hJB⟩:=hMain rfl hFillA hFillB
  exact GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle.actual_recurrent_identity_parameter_rigidity hd ha hb hCut haB C hA hB hJA hJB
    hAQC hBQC hα hβ hαInf hβInf W hNext hGrowth

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle

namespace GeneralMultibrot.FullFiberSpecialized.ActualPeriodicLandingSurvivorTransfer
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCommonMarkedSectorTransfer GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2800000

/- Exact original declaration: GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer.actual_common_periodic_landing_return_equiv -/
theorem actual_common_periodic_landing_return_equiv {d r:ℕ} (hd:2≤d) (hr:0<r)
    {a b z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hu:u∈eventualPhaseSet d 0 r)
    (hza:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwb:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>] 0) (𝓝 w)) (k:ℕ):
    orbitPoint d a z k=z↔orbitPoint d b w k=w:=by
  have hV:=eventualPhaseSet_pow_forward hu k
  have hIa:=image_ray_lands hd (globalChart d hd) ha.1 hu.1 k hza
  have hIb:=image_ray_lands hd (globalChart d hd) hb.1 hu.1 k hwb
  have he:=GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd hr hu hV ha hb hCut
  constructor
  · intro hz
    rw [hz] at hIa
    obtain ⟨y,h1,h2⟩:=he.1 ⟨z,hza,hIa⟩
    exact (tendsto_nhds_unique hIb h2).trans (tendsto_nhds_unique h1 hwb)
  · intro hw
    rw [hw] at hIb
    obtain ⟨y,h1,h2⟩:=he.2 ⟨w,hwb,hIb⟩
    exact (tendsto_nhds_unique hIa h2).trans (tendsto_nhds_unique h1 hza)

end GeneralMultibrot.FullFiberSpecialized.ActualPeriodicLandingSurvivorTransfer

namespace GeneralMultibrot.FullFiberSpecialized.ActualPeriodicLandingSurvivorTransfer
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCommonMarkedSectorTransfer GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2800000

/- Exact original declaration: GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer.actual_common_periodic_landing_exact_period -/
theorem actual_common_periodic_landing_exact_period {d r p:ℕ} (hd:2≤d) (hr:0<r)
    {a b z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hu:u∈eventualPhaseSet d 0 r)
    (hza:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwb:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>] 0) (𝓝 w))
    (hz:ExactPeriodicPoint d a z p):ExactPeriodicPoint d b w p:=by
  have hEq(k:ℕ):orbitPoint d a z k=z↔orbitPoint d b w k=w:=GeneralMultibrot.FullFiberSpecialized.ActualPeriodicLandingSurvivorTransfer.actual_common_periodic_landing_return_equiv hd hr ha hb hCut hu hza hwb k
  have hwP:IsPeriodicPt (criticalIter d b) p w:=(hEq p).1 hz.periodic.2
  let q:=minimalPeriod (criticalIter d b) w
  have hq:0<q:=hwP.minimalPeriod_pos hz.1
  have hzq:IsPeriodicPt (criticalIter d a) q z:=(hEq q).2 (iterate_minimalPeriod (f:=criticalIter d b) (x:=w))
  have hle:p≤q:=by rw [←hz.2];exact hzq.minimalPeriod_le hq
  have hge:q≤p:=hwP.minimalPeriod_le hz.1
  exact ⟨hz.1,le_antisymm hge hle⟩

end GeneralMultibrot.FullFiberSpecialized.ActualPeriodicLandingSurvivorTransfer

namespace GeneralMultibrot.FullFiberSpecialized.ActualPairedSatelliteState
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCommonInitialPortrait GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualHybridChildSurvivorCharacterization
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3000000

/- Exact original declaration: GeneralMultibrot.ActualPairedSatelliteState.actual_common_full_periodic_portrait -/
theorem actual_common_full_periodic_portrait {d r p:ℕ} (hd:2≤d) (hr:0<r)
    {a b x y u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hx:ExactPeriodicPoint d a x p) (hu:u∈eventualPhaseSet d 0 r)
    (hLu:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 x))
    (hRu:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 y)) :
    ExactPeriodicPoint d b y p ∧ landingAngles d hd a x=landingAngles d hd b y ∧
      actualLandedPhases d hd a x⊆eventualPhaseSet d 0 r ∧
      actualLandedPhases d hd b y⊆eventualPhaseSet d 0 r := by
  have hy:=GeneralMultibrot.FullFiberSpecialized.ActualPeriodicLandingSurvivorTransfer.actual_common_periodic_landing_exact_period hd hr ha hb hCut hu hLu hRu hx
  have huP:u^(d^r)=u:=by simpa using hu.2
  have hμA:=norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 x p hx.periodic)).ne')
  have hμB:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hb.2.1 y p hy.periodic)).ne')
  have hA(v:ℂ)(hv:v∈actualLandedPhases d hd a x):v∈eventualPhaseSet d 0 r:=
    ⟨hv.1,by simpa using periodic_anchor_forces_every_landing_phase hd ha.1 hx hμA hr hu.1 hv.1 hLu hv.2 huP⟩
  have hB(v:ℂ)(hv:v∈actualLandedPhases d hd b y):v∈eventualPhaseSet d 0 r:=
    ⟨hv.1,by simpa using periodic_anchor_forces_every_landing_phase hd hb.1 hy hμB hr hu.1 hv.1 hRu hv.2 huP⟩
  refine ⟨hy,?_,hA,hB⟩
  ext θ
  constructor
  · intro hθ
    have hE:=hA (phaseAngle θ) ⟨norm_phaseAngle θ,hθ⟩
    obtain ⟨z,hzu,hzθ⟩:ActualColand d hd b u (phaseAngle θ):=
      (GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd hr hu hE ha hb hCut).1 ⟨x,hLu,hθ⟩
    exact (tendsto_nhds_unique hzu hRu) ▸ hzθ
  · intro hθ
    have hE:=hB (phaseAngle θ) ⟨norm_phaseAngle θ,hθ⟩
    obtain ⟨z,hzu,hzθ⟩:ActualColand d hd a u (phaseAngle θ):=
      (GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd hr hu hE ha hb hCut).2 ⟨y,hRu,hθ⟩
    exact (tendsto_nhds_unique hzu hLu) ▸ hzθ

end GeneralMultibrot.FullFiberSpecialized.ActualPairedSatelliteState

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSPrimitiveBetaPair
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualHybridPhaseEquivariance
open GeneralMultibrot.ActualHybridIntrinsicDivider GeneralMultibrot.ActualBetaNoncut
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualArbitraryChildPhaseNoncut
open GeneralMultibrot.ActualAKLSPrimitiveBetaCore GeneralMultibrot.ActualAKLSContactModelAlignment
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSPrimitiveBetaPair
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 5500000

/- Exact original declaration: GeneralMultibrot.ActualAKLSPrimitiveBetaPair.actual_common_primitive_beta -/
theorem actual_common_primitive_beta {d p s:ℕ}(hd:2≤d)(hs:2≤s)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b p}(C:SharedRelativeCharts S)
    (T:PrimitiveLiftData (s:=s) C)(D:SharedRelativeCharts T.new)
    (hJA:IsHomeomorph D.Ca.J):
    Nonempty (CommonPrimitiveBeta D):=by
  let n:=p*s
  have hn:0<n:=T.new.base.hn
  have hPer:(phaseAngle (0:ℝ))^(d^1)=phaseAngle 0:=by simp [phaseAngle]
  obtain ⟨β,hβF,hβJ,hβLand⟩:=periodic_ray_lands hd (globalChart d hd) D.Ca.ha.1
    (norm_phaseAngle (0:ℝ)) one_pos hPer
  have hβA:(0:ℝ)∈landingAngles d hd D.Ca.a β:=hβLand
  have hβK:β∈filledJuliaSet d D.Ca.a:=(isClosed_filledJuliaSet hd _).frontier_subset hβJ
  have hβK':β∈D.Ca.J '' littleFill T.new.base.left.L:=D.Ca.Img.symm ▸ hβK
  obtain ⟨x,hx,hxJ⟩:=hβK'
  have hxFix:(criticalIter d a)^[n] x=x:=by
    apply hJA.injective
    rw [D.Ca.Conj _ (D.Ca.KV hx),hxJ]
    simpa only [iterate_one] using hβF
  have hxP:=actual_primitive_lift_full_period hd hs ha.1 S.base.hn C.Ca T.Na
    T.new.base.left.L T.nestA T.imageA T.primitiveA hx hxFix
  have hNonA:IsPreconnected (littleFill T.new.base.left.L\{x}):=by
    let E:=hJA.homeomorph D.Ca.J
    apply E.isEmbedding.isInducing.isPreconnected_image.mp
    change IsPreconnected (D.Ca.J '' (littleFill T.new.base.left.L\{x}))
    rw [image_diff hJA.injective,image_singleton,D.Ca.Img,hxJ]
    exact (actual_angle_zero_noncut hd D.Ca.ha.1 hβA).isPreconnected
  have hNEA:(littleFill T.new.base.left.L\{x}).Nonempty:=by
    obtain ⟨z,hz,w,hw,hzw⟩:=actual_little_fill_nontrivial hd hn T.new.base.left.L T.new.base.left.h0
    by_cases he:z=x
    · exact ⟨w,hw,fun h=>hzw (he.trans h.symm)⟩
    · exact ⟨z,hz,he⟩
  have hConnA: IsPreconnected (littleFill T.new.base.left.L):=
    (actual_littleFill_connected hd hn T.new.base.left.L T.new.base.left.hU T.new.base.left.hVb
      T.new.base.left.hVf T.new.base.left.hSkip T.new.base.left.h0).isPreconnected
  obtain ⟨u,hu,hUPer,hUL⟩:=actual_physical_fixed_return_access_of_noncut hd ha hxP
    (tracked_fill_subset_global hn T.new.base.left) (fun z hz=>littleFill_return_invariant _ hz)
    hConnA hx hNonA hNEA
  have hUP:u^(d^n)=u:=by simpa using hUPer
  obtain ⟨A,hAU⟩:=exists_real_angle hu
  have hA:A∈landingAngles d hd a x:=by
    change Tendsto (rayPt _ a (phaseAngle A)) _ _
    rw [hAU];exact hUL
  have hAP:(phaseAngle A)^(d^n)=phaseAngle A:=by rwa [hAU]
  obtain ⟨y,_,_,hYLand⟩:=periodic_ray_lands hd (globalChart d hd) hb.1 hu hn hUP
  have hB:A∈landingAngles d hd b y:=by
    change Tendsto (rayPt _ b (phaseAngle A)) _ _
    rw [hAU];exact hYLand
  have hUE:u∈eventualPhaseSet d 0 n:=⟨hu,by simpa using hUP⟩
  obtain ⟨hyP,hClass,_,_⟩:=GeneralMultibrot.FullFiberSpecialized.ActualPairedSatelliteState.actual_common_full_periodic_portrait hd hn ha hb hCut hxP hUE hUL hYLand
  have hy:y∈littleFill T.new.base.right.L:=
    T.new.base.higherMarkTransfer hn le_rfl hUE hxP hUL hYLand hx
  have hNonGeo:=actual_arbitrary_little_phase_noncut (i:=0) hd hn hn hb.1
    T.new.base.right.L T.new.base.right.hU T.new.base.right.hVc T.new.base.right.hVb
    T.new.base.right.hVf T.new.base.right.hSkip T.new.base.right.h0
    (by simpa only [iterate_zero,image_id] using hy) hB hAP
  have hNonB:IsPreconnected (littleFill T.new.base.right.L\{y}):=by
    simpa only [iterate_zero,image_id] using hNonGeo.2.2.2
  have hNEB:(littleFill T.new.base.right.L\{y}).Nonempty:=by
    simpa only [iterate_zero,image_id] using hNonGeo.2.2.1
  have hAx:D.Ca.J D.x≠0:=by
    intro he
    have h:=critical_orbit_cannot_meet_preperiodic D.Ca.ha (m:=0) (n:=1) one_pos
      (by simpa [orbitPoint] using D.hxMod.periodic.2) 0
    exact h (by simpa only [criticalOrbit_zero] using he.symm)
  have hBy:D.Cb.J D.y≠0:=by
    intro he
    have h:=critical_orbit_cannot_meet_preperiodic D.Cb.ha (m:=0) (n:=1) one_pos
      (by simpa [orbitPoint] using D.hyMod.periodic.2) 0
    exact h (by simpa only [criticalOrbit_zero] using he.symm)
  have hxNe:x≠D.x:=by
    intro he
    have e:=actual_intrinsic_divider_has_no_fixed_return_access hd hn ha.1 D.Ca.ha.1
      T.new.base.left.L D.Ca.Jc D.Ca.Ji D.Ca.Vo D.Ca.KV D.Ca.VU D.Ca.Conj D.Ca.Img
      D.hxK D.hxP.periodic.2 hAx D.hDivA
    exact e (he ▸ (show (markedPhases d n 1 hd a x).Nonempty from ⟨u,hu,hUPer,hUL⟩))
  have hyNe:y≠D.y:=by
    intro he
    have e:=actual_intrinsic_divider_has_no_fixed_return_access hd hn hb.1 D.Cb.ha.1
      T.new.base.right.L D.Cb.Jc D.Cb.Ji D.Cb.Vo D.Cb.KV D.Cb.VU D.Cb.Conj D.Cb.Img
      D.hyK D.hyP.periodic.2 hBy D.hDivB
    exact e (he ▸ (show (markedPhases d n 1 hd b y).Nonempty from ⟨u,hu,hUPer,hYLand⟩))
  exact ⟨⟨x,y,A,hx,hy,hxP,hyP,hA,hB,hAP,hClass,hNonA,hNonB,hNEA,hNEB,hxNe,hyNe⟩⟩

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSPrimitiveBetaPair

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSPrimitiveNetworkRigidityCore
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualAKLSPrimitiveBetaPair GeneralMultibrot.ActualAKLSCyclePhaseGerms
open GeneralMultibrot.ActualAKLSPrimitivePhaseNetwork GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
open GeneralMultibrot.ActualAKLSPhysicalModelQC GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualAKLSPrimitiveNetworkRigidityCore
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4500000

/- Exact original declaration: GeneralMultibrot.ActualAKLSPrimitiveNetworkRigidityCore.actual_original_plane_primitive_terminal_of_model_QC_core -/
theorem actual_original_plane_primitive_terminal_of_model_QC_core {d p s:ℕ}(hd:2≤d)(hs:2≤s)(hRigid:PhysicalNetworkRigidityForFinitePhases hd)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)(haB:a∈frontier (multibrotSet d))
    {S:StrongPairedReturn d hd a b p}(C:SharedRelativeCharts S)
    (T:PrimitiveLiftData (s:=s) C)(N:SharedRelativeCharts T.new)(P:PhaseFamily N)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic N.Ca.J bA)
    (hQB:NoWanderingDomains.IsQCAnalytic N.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>N.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>N.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {M:ℂ→ℂ}{bM:NoWanderingDomains.BeltramiCoeff}
    (hM:NoWanderingDomains.IsQCAnalytic M bM)(hM0:M 0=0)
    (hMC:∀z:ℂ,M (criticalIter d N.Ca.a z)=criticalIter d N.Cb.a (M z))
    {ω:ℂ}(hRay:∀w:ℂ,‖w‖=1→∀t>0,
      M (rayPt (fun p=>globalChi d hd p.1 p.2) N.Ca.a w t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) N.Cb.a (ω*w) t)
    (hLabels:∀m w,w∈physicalFullPulledPhases T.new.base.left m N.x→P.Hb m w=ω*P.Ha m w):a=b:=by
  obtain ⟨B⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSPrimitiveBetaPair.actual_common_primitive_beta hd hs ha hb hCut C T N hQA.1.1
  obtain ⟨H₀,bH,hQC,hH0,hImg,hEq,⟨U,hU,hKU,hConj⟩,hMark⟩:=
    actual_physical_return_comparison_of_model_QC hd ha hb N P hQA hQB hM hM0 hMC hRay hLabels
  have hXY:=actual_common_primitive_beta_comparison hd ha hb N P B hQA.1.1 hQB.1.1 hα hβ hInf hInG
    hLabels hM.1.1.continuous hEq hRay
  obtain ⟨D⟩:=actual_cycle_phase_germs hd T.new.base.hn T.new.base.left T.new.base.right
    hQC hImg hU hKU hConj
  exact actual_original_plane_primitive_terminal_rigidity_core hd hs hRigid ha hb haB C T N B hQC hH0 hXY hImg hU hKU hConj D

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSPrimitiveNetworkRigidityCore

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentBoundaryModelTransfer
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSRecurrentModelOriginalLabels GeneralMultibrot.ActualAKLSModelEmptyInterior
open GeneralMultibrot.ActualAKLSNoPeriodicFatou
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualAKLSRecurrentBoundaryModelTransfer
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 1700000

/- Exact original declaration: GeneralMultibrot.ActualAKLSRecurrentBoundaryModelTransfer.actual_recurrent_boundary_model_QC -/
theorem actual_recurrent_boundary_model_QC {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (haB:a∈frontier (multibrotSet d))
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hA:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)(hB:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hαInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hβInf:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (W:ℕ→PrincipalState C 1 1)(hNext:∀i,PrincipalNext (W i) (W (i+1)))
    (hGrowth:∀i,(W 0).1+2*i≤(W i).1):
    ∃P:PhaseFamily C,∃ζ:ℂ,‖ζ‖=1∧ζ^(d-1)=1∧
      (∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Hb m w=ζ*P.Ha m w)∧
      ∃M:ℂ→ℂ,∃bM:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic M bM∧M 0=0∧
        (∀z:ℂ,M (criticalIter d C.Ca.a z)=criticalIter d C.Cb.a (M z))∧
        ∀u:ℂ,‖u‖=1→∀t:ℝ,0<t→
          M (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a u t)=
            rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (ζ*u) t:=by
  have hEmptyA:=actual_repellingInfinite_boundary_no_interior hd ha haB
  have hEmpty:=actual_model_empty_interior_from_parent S.base.hn C.Ca hEmptyA
  exact GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle.actual_recurrent_model_QC_with_original_labels hd ha hb hCut C hA hB hα hβ hαInf hβInf W hNext hGrowth hEmpty

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentBoundaryModelTransfer

namespace GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualEventualLandingMotion
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.RepellingRayStability GeneralMultibrot.MovingOrbitInverse
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2500000

/- Exact original declaration: GeneralMultibrot.ActualFiniteCutRationalLamination.actual_rational_lamination_eq_of_indistinguishable -/
theorem actual_rational_lamination_eq_of_indistinguishable {d:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b):
    RationalLamination d hd a=RationalLamination d hd b:=by
  ext uv
  let u:=uv.1
  let v:=uv.2
  change (RationalPhase u∧RationalPhase v∧ActualColand d hd a u v)↔
    (RationalPhase u∧RationalPhase v∧ActualColand d hd b u v)
  by_cases hu:RationalPhase u
  swap
  · simp [hu]
  by_cases hv:RationalPhase v
  swap
  · simp [hv]
  have hu0:=hu
  have hv0:=hv
  obtain ⟨q,hq,hqP⟩:=hu
  obtain ⟨q',hq',hqP'⟩:=hv
  obtain ⟨m,n,hn,hP⟩:=root_of_unity_eventually_periodic d hq hqP
  obtain ⟨m',n',hn',hP'⟩:=root_of_unity_eventually_periodic d hq' hqP'
  let M:=max m m'
  let N:=n*n'
  have hN:0<N:=Nat.mul_pos hn hn'
  have hU0:u∈eventualPhaseSet d M n:=eventualPhaseSet_of_early_periodicity (le_max_left _ _) (rational_phase_norm hu0) hP
  have hV0:v∈eventualPhaseSet d M n':=eventualPhaseSet_of_early_periodicity (le_max_right _ _) (rational_phase_norm hv0) hP'
  have hU:u∈eventualPhaseSet d M N:=eventualPhaseSet_period_mul hU0 n'
  have hV:v∈eventualPhaseSet d M N:=by
    dsimp [N]
    rw [Nat.mul_comm]
    exact eventualPhaseSet_period_mul hV0 n
  simpa only [hu0,hv0,true_and] using GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd hN hU hV ha hb hCut

end GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSPairedContactFansRepelling
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualAKLSPairedContactFans
open GeneralMultibrot.ActualAKLSPairedContactFansRepelling
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3000000

/- Exact original declaration: GeneralMultibrot.ActualAKLSPairedContactFansRepelling.actual_paired_full_contact_fans_of_indistinguishable -/
theorem actual_paired_full_contact_fans_of_indistinguishable
    {d n:ℕ}(hd:2≤d)(hn:0<n){a b x y:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {θ₀:ℝ}(hθA:θ₀∈landingAngles d hd a x)(hθB:θ₀∈landingAngles d hd b y)
    (hPer:(phaseAngle θ₀)^(d^n)=phaseAngle θ₀)
    (hTwo:∃θ∈landingAngles d hd a x,phaseAngle θ≠phaseAngle θ₀):
    Nonempty (MatchedContactFans d hd a b x y n
      (cycleMultiplier d a x n) (cycleMultiplier d b y n) θ₀):=
  actual_paired_full_contact_fans_repellingInfinite hd hn ha hb
    (actual_common_anchor_full_portrait_of_lamination hd hn ha hb
      (GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_rational_lamination_eq_of_indistinguishable hd ha hb hCut) hθA hθB hPer)
    hθA hPer hTwo

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSPairedContactFansRepelling

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSSatelliteContactGroup
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualParentCharacteristicGapTransfer
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualSatelliteChildGapAssignment GeneralMultibrot.ActualArbitraryChildPhaseNoncut
open GeneralMultibrot.ActualAKLSCyclePhaseGerms GeneralMultibrot.ActualAKLSActualBandFamily
open GeneralMultibrot.ActualAKLSPairedContactFans GeneralMultibrot.ActualAKLSPairedContactFansRepelling
open GeneralMultibrot.ActualAKLSPhysicalAccessContour GeneralMultibrot.ActualAKLSContactCoordinateBuild
open GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualAKLSSatelliteContactGroup
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 6500000

/- Exact original declaration: GeneralMultibrot.ActualAKLSSatelliteContactGroup.actual_satellite_contact_group -/
theorem actual_satellite_contact_group {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {a b x y z w:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (Az:TrackedReturn d hd a (p*q))(Bz:TrackedReturn d hd b (p*q))
    {H:ℂ→ℂ}(G:CyclePhaseGerms hd (Nat.mul_pos hx.1 (by omega)) Az Bz H)
    (hxK:x∈littleFill Az.L)(hyK:y∈littleFill Bz.L)(hXY:H x=y)
    {A:ℝ}(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    (hz:ExactPeriodicPoint d a z (p*q))(hw:ExactPeriodicPoint d b w (p*q))
    (hzK:z∈littleFill Az.L)(hwK:w∈littleFill Bz.L)(hZW:H z=w)
    {T:ℝ}(hZ:T∈landingAngles d hd a z)(hW:T∈landingAngles d hd b w)
    (r:Fin p):
    let X:=(criticalIter d a)^[r.val] x
    let Y:=(criticalIter d b)^[r.val] y
    ∃C:ℂ→ℂ,∃βC:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic C βC∧C X=Y∧
      (∀θ∈landingAngles d hd a X,∃s>0,∀t∈Ioo 0 s,
        C (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle θ) t)=
          rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle θ) t∧
        C=ᶠ[𝓝 (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle θ) t)]
          (fun v=>globalChi d hd b (globalPhi d hd a v)))∧
      ∀j:Fin q,∃δ>0,∀v∈(((criticalIter d a)^[(groupIndex r j).val] '' littleFill Az.L)\{X})∩ball X δ,
        C=ᶠ[𝓝 v]G.J (groupIndex r j):=by
  let n:=p*q
  have hn:0<n:=Nat.mul_pos hx.1 (by omega)
  let f:=criticalIter d a
  let g:=criticalIter d b
  let X:=f^[r.val] x
  let Y:=g^[r.val] y
  let R:ℝ:=((d^r.val:ℕ):ℝ)*A
  have hR:(phaseAngle R)=(phaseAngle A)^(d^r.val):=phaseAngle_pow A _
  have hRA:R∈landingAngles d hd a X:=by
    change Tendsto (rayPt _ a (phaseAngle R)) _ _
    rw [hR];exact image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle A) r.val hA
  have hRB:R∈landingAngles d hd b Y:=by
    change Tendsto (rayPt _ b (phaseAngle R)) _ _
    rw [hR];exact image_ray_lands hd (globalChart d hd) hb.1 (norm_phaseAngle A) r.val hB
  have hrN:r.val<n:=by have hr:=r.isLt;dsimp [n];nlinarith
  obtain ⟨hRP,hRM⟩:=actual_exact_shifted_phase_period (d:=d) hrN.le hAP hAM
  rw [←hR] at hRP hRM
  have hXP:ExactPeriodicPoint d a X p:=exact_periodic_shift hx r.val
  have hYP:ExactPeriodicPoint d b Y p:=exact_periodic_shift hy r.val
  let U:ℝ:=((d^p:ℕ):ℝ)*R
  have hUR:phaseAngle U=(phaseAngle R)^(d^p):=phaseAngle_pow R _
  have hUL:U∈landingAngles d hd a X:=by
    change Tendsto (rayPt _ a (phaseAngle U)) _ _
    rw [hUR]
    have he:=image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle R) p hRA
    rw [hXP.periodic.2] at he
    exact he
  have hTwo:phaseAngle U≠phaseAngle R:=fun he=>by have hh:=hRM p hx.1 (hUR.symm.trans he);dsimp [n] at hh;have hp:=hx.1;nlinarith
  obtain ⟨D⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSPairedContactFansRepelling.actual_paired_full_contact_fans_of_indistinguishable hd hn ha hb hCut hRA hRB hRP ⟨U,hUL,hTwo⟩
  let K(i:Fin q):Set ℂ:=f^[(groupIndex r i).val] '' littleFill Az.L
  let K'(i:Fin q):Set ℂ:=g^[(groupIndex r i).val] '' littleFill Bz.L
  have hxPhase(i:Fin q):f^[(groupIndex r i).val] x=X:=by
    change f^[r.val+p*i.val] x=f^[r.val] x
    rw [iterate_add_apply,iterate_mul,Function.iterate_fixed hx.periodic.2]
  have hyPhase(i:Fin q):g^[(groupIndex r i).val] y=Y:=by
    change g^[r.val+p*i.val] y=g^[r.val] y
    rw [iterate_add_apply,iterate_mul,Function.iterate_fixed hy.periodic.2]
  have hXK(i:Fin q):X∈K i:=⟨x,hxK,hxPhase i⟩
  have hYK(i:Fin q):Y∈K' i:=⟨y,hyK,hyPhase i⟩
  have hNC(i:Fin q):IsCompact (K i)∧IsPreconnected (K i)∧(K i\{X}).Nonempty∧IsPreconnected (K i\{X}):=
    actual_arbitrary_little_phase_noncut hd hn (groupIndex r i).isLt ha.1 Az.L Az.hU Az.hVc Az.hVb Az.hVf Az.hSkip Az.h0 (hXK i) hRA hRP
  have hNC'(i:Fin q):IsCompact (K' i)∧IsPreconnected (K' i)∧(K' i\{Y}).Nonempty∧IsPreconnected (K' i\{Y}):=
    actual_arbitrary_little_phase_noncut hd hn (groupIndex r i).isLt hb.1 Bz.L Bz.hU Bz.hVc Bz.hVb Bz.hVf Bz.hSkip Bz.h0 (hYK i) hRB hRP
  have hGlobA:MapsTo f (filledJuliaSet d a) (filledJuliaSet d a):=fun z hz=>by rwa [←preimage_filledJuliaSet hd a] at hz
  have hGlobB:MapsTo g (filledJuliaSet d b) (filledJuliaSet d b):=fun z hz=>by rwa [←preimage_filledJuliaSet hd b] at hz
  have hKA(i:Fin q):K i⊆filledJuliaSet d a:=image_subset_iff.2 ((hGlobA.iterate _).comp (tracked_fill_subset_global hn Az))
  have hKB(i:Fin q):K' i⊆filledJuliaSet d b:=image_subset_iff.2 ((hGlobB.iterate _).comp (tracked_fill_subset_global hn Bz))
  let C₀:=f^[r.val] '' littleFill Az.L
  have hC₀:K ⟨0,by omega⟩=C₀:=by simp [K,groupIndex,C₀]
  have hShift(i:Fin q):f^[p*i.val] '' C₀=K i:=by
    dsimp [C₀,K,groupIndex]
    rw [image_image]
    congr 1
    funext z
    rw [←iterate_add_apply,add_comm]
  have hNcShift:∀i<q,IsPreconnected ((f^[p*i] '' C₀)\{X}):=by
    intro i hi
    rw [hShift ⟨i,hi⟩]
    exact (hNC _).2.2.2
  obtain ⟨LA,LB,hGap,hInj,hMat,hCover⟩:=actual_assign_satellite_children_to_distinct_gaps hd hq ha.1 hXP
    (ha.2.1 _ _ hXP.periodic) hRA hRP hRM (K:=filledJuliaSet d a) subset_rfl (hGlobA.iterate p)
    (hC₀ ▸ (hNC ⟨0,by omega⟩).2.1)
    (hC₀ ▸ hXK ⟨0,by omega⟩)
    (hC₀ ▸ (hNC ⟨0,by omega⟩).2.2.1)
    (hC₀ ▸ hKA ⟨0,by omega⟩) hNcShift
  have hSector(i:Fin q):K i\{X}⊆gapSector hd a X (LA i) (LB i):=by
    have h:=(hMat i).2
    rw [hShift i] at h
    exact h
  have hContact(i:Fin q):G.J (groupIndex r i) X=Y:=by
    rw [←hxPhase i,G.hTransfer _ _ hxK,hXY,hyPhase i]
  have hInv(i:Fin q):MapsTo (f^[n]) (K i) (K i):=by
    rintro _ ⟨v,hv,rfl⟩
    rw [←iterate_add_apply,add_comm n,iterate_add_apply]
    exact mem_image_of_mem _ (littleFill_return_invariant Az.L hv)
  have hZp(i:Fin q):f^[(groupIndex r i).val] z∈K i\{X}:=by
    refine ⟨mem_image_of_mem _ hzK,?_⟩
    intro he
    have hPer:=exact_periodic_shift hz (groupIndex r i).val
    change f^[(groupIndex r i).val] z=X at he
    change ExactPeriodicPoint d a (f^[(groupIndex r i).val] z) (p*q) at hPer
    rw [he] at hPer
    have hEq:=hPer.2.symm.trans hXP.2
    have hp:=hx.1;nlinarith
  have hWp(i:Fin q):g^[(groupIndex r i).val] w∈K' i\{Y}:=by
    refine ⟨mem_image_of_mem _ hwK,?_⟩
    intro he
    have hPer:=exact_periodic_shift hw (groupIndex r i).val
    change g^[(groupIndex r i).val] w=Y at he
    change ExactPeriodicPoint d b (g^[(groupIndex r i).val] w) (p*q) at hPer
    rw [he] at hPer
    have hEq:=hPer.2.symm.trans hYP.2
    have hp:=hy.1;nlinarith
  let P(i:Fin q):MarkedPhaseInput d hd a b X Y n:=
    { K:=K i,K':=K' i,H:=G.J (groupIndex r i),βH:=G.β (groupIndex r i),
      hK:=(hNC i).1,hKa:=hKA i,hKb:=hKB i,hx:=hXK i,hy:=hYK i,
      hConn:=(hNC i).2.2.2,hConn':=(hNC' i).2.2.2,hFull':=(hNC' i).2.1,
      hInv:=hInv i,hQC:=G.hJ _,hHy:=hContact i,hHK:=G.hImg _,hConj:=
        Filter.eventually_of_mem ((G.hU _).1.mem_nhds ((G.hU _).2 (hXK i))) (G.hRet _),
      A:=LA i,B:=LB i,hGap:=(hGap i).1,hB1:=(hGap i).2,hSector:=hSector i,
      z:=f^[(groupIndex r i).val] z,w:=g^[(groupIndex r i).val] w,hZ:=hZp i,hW:=hWp i,
      u:=(phaseAngle T)^(d^(groupIndex r i).val),hu:=by simp [norm_phaseAngle],
      hMarkA:=image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle T) (groupIndex r i).val hZ,
      hMarkB:=image_ray_lands hd (globalChart d hd) hb.1 (norm_phaseAngle T) (groupIndex r i).val hW }
  obtain ⟨C,bC,hC,hCY,hRay,hCanon,hRec⟩:=actual_marked_phase_band_family hn ha.1 hb.1 D P hInj
  refine ⟨C,bC,hC,hCY,?_,hRec⟩
  intro θ hθ
  obtain ⟨k,hk₀,hk₁⟩:=normalize_angle_interval R θ
  obtain ⟨j,hj,hjEq⟩:=D.hACover _ ⟨landingAngles_add_int hθ k,hk₀,hk₁⟩
  have hPhase:phaseAngle (D.Da.R j).angle=phaseAngle θ:=by rw [hjEq,phaseAngle_add_int]
  have hPhase':phaseAngle (D.Db.R j).angle=phaseAngle θ:=by rw [←D.hLabels j hj.le,hPhase]
  obtain ⟨Ta,hTa⟩:=hRay j hj.le
  obtain ⟨Tb,hTb⟩:=hCanon j hj.le
  let M:=min Ta Tb
  let h:=Real.exp (M*Real.log ((d:ℝ)^n))
  have hLog:0<Real.log ((d:ℝ)^n):=Real.log_pos (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne')
  refine ⟨h,Real.exp_pos _,?_⟩
  intro t ht
  let s:=Real.log t/Real.log ((d:ℝ)^n)
  have hs:s<M:=(div_lt_iff₀ hLog).2 ((Real.log_lt_iff_lt_exp ht.1).2 ht.2)
  have he:Real.exp (s*Real.log ((d:ℝ)^n))=t:=by dsimp [s];rw [div_mul_cancel₀ _ hLog.ne',Real.exp_log ht.1]
  have hAeq:realRayTime d hd a (phaseAngle (D.Da.R j).angle) n s=rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle θ) t:=by rw [hPhase];unfold realRayTime ActualAKLSPeriodicRaySeedPullback.actualRay;rw [he]
  have hBeq:realRayTime d hd b (phaseAngle (D.Db.R j).angle) n s=rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle θ) t:=by rw [hPhase'];unfold realRayTime ActualAKLSPeriodicRaySeedPullback.actualRay;rw [he]
  have h₁:=hTa s (hs.le.trans (min_le_left _ _))
  have h₂:=hTb s (hs.le.trans (min_le_right _ _))
  rw [hAeq,hBeq] at h₁
  rw [hAeq] at h₂
  exact ⟨h₁,h₂⟩

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSSatelliteContactGroup

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSSatellitePhaseNetwork
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualAKLSCyclePhaseGerms GeneralMultibrot.ActualAKLSSatelliteContacts
open GeneralMultibrot.ActualAKLSSatelliteContactGroup GeneralMultibrot.ActualAKLSPhysicalModelQC
open GeneralMultibrot.ActualAKLSWholeLittleCycleComparison GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualAKLSSatellitePhaseNetwork
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 6500000

/- Exact original declaration: GeneralMultibrot.ActualAKLSSatellitePhaseNetwork.actual_satellite_phase_network -/
theorem actual_satellite_phase_network {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {a b x y z w:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (Pa:TrackedReturn d hd a p)(Pb:TrackedReturn d hd b p)
    (Ta:TrackedReturn d hd a (p*q))(Tb:TrackedReturn d hd b (p*q))
    (hNestA:littleFill Ta.L⊆littleFill Pa.L)(hNestB:littleFill Tb.L⊆littleFill Pb.L)
    (hxK:x∈littleFill Ta.L)(hyK:y∈littleFill Tb.L)
    {A:ℝ}(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    {H:ℂ→ℂ}{βH:NoWanderingDomains.BeltramiCoeff}
    (hQC:NoWanderingDomains.IsQCAnalytic H βH)(hH0:H 0=0)(hXY:H x=y)
    (hImg:H '' littleFill Ta.L=littleFill Tb.L)
    (hConj:∀v∈littleFill Ta.L,(criticalIter d b)^[p*q] (H v)=H ((criticalIter d a)^[p*q] v))
    (hz:ExactPeriodicPoint d a z (p*q))(hw:ExactPeriodicPoint d b w (p*q))
    (hzK:z∈littleFill Ta.L)(hwK:w∈littleFill Tb.L)(hZW:H z=w)
    {T:ℝ}(hZ:T∈landingAngles d hd a z)(hW:T∈landingAngles d hd b w)
    (D:CyclePhaseGerms hd (Nat.mul_pos hx.1 (by omega)) Ta Tb H):
    Nonempty (SatellitePhysicalNetworkData Ta Tb x y A D):=by
  classical
  let n:=p*q
  have hn:0<n:=Nat.mul_pos hx.1 (by omega)
  let La:=Ta.L
  let Lb:=Tb.L
  let f:=criticalIter d a
  let g:=criticalIter d b
  let K(i:Fin n):Set ℂ:=f^[i.val] '' littleFill La
  let X(r:Fin p):ℂ:=f^[r.val] x
  let Y(r:Fin p):ℂ:=g^[r.val] y
  let grp(i:Fin n):Fin p:=residueGroup hx.1 i
  let θ(i:Fin n):ℝ:=(d:ℝ)^i.val*A
  choose C β hC hCX hRayAll hPatchAll using fun r:Fin p=>
    GeneralMultibrot.FullFiberSpecialized.ActualAKLSSatelliteContactGroup.actual_satellite_contact_group hd hq ha hb hCut hx hy Ta Tb D hxK hyK hXY hA hB hAP hAM
      hz hw hzK hwK hZW hZ hW r
  obtain ⟨Q,hQcont,hQbij,hQ0,hQstep,hQorbit⟩:=
    actual_satellite_little_cycle_comparison hd hq ha hb hx hy Pa Pb Ta Tb hNestA hNestB hxK hyK
      hA hB hAP hAM hQC hH0 hXY hImg hConj
  have hContact:=actual_satellite_all_contacts hd hq ha hx Pa Ta hNestA hxK hA hAP hAM
  have hLK(i:Fin n):K i⊆littleCycle La:=fun z hz=>by
    obtain ⟨w,hw,he⟩:=hz
    exact mem_littleCycle.2 ⟨i.val,i.isLt,w,hw,he⟩
  have hUnion: (⋃i:Fin n,K i)⊆littleCycle La:=iUnion_subset hLK
  have hQIter(v:ℂ)(hv:v∈littleFill La)(i:ℕ):Q (f^[i] v)=g^[i] (H v):=by
    have hvL:v∈littleCycle La:=mem_littleCycle.2 ⟨0,hn,v,hv,by simp⟩
    induction i with
    | zero=>simpa using hQ0 hv
    | succ i ih=>
      rw [iterate_succ_apply',iterate_succ_apply',hQstep _ (littleCycle_forward hn La hvL i),ih]
  have hHq(i:Fin n):EqOn (D.J i) Q (K i):=by
    rintro z ⟨v,hv,rfl⟩
    exact (D.hTransfer i v hv).trans (hQIter v hv i.val).symm
  have hXInj:Injective X:=by
    intro i j he
    apply Fin.ext
    have I:=Function.iterate_injOn_Iio_minimalPeriod (f:=f) (x:=x)
    rw [hx.2] at I
    exact I i.isLt j.isLt he
  have hXR(i:Fin n):f^[i.val] x=X (grp i):=actual_periodic_residue hx i
  have hYR(i:Fin n):g^[i.val] y=Y (grp i):=actual_periodic_residue hy i
  have hKM(i:Fin n):IsCompact (K i):=(littleFill_isCompact La).image (return_continuous d a i)
  have hKC(i:Fin n):IsConnected (K i):=
    (actual_littleFill_connected hd hn La Ta.hU Ta.hVb Ta.hVf Ta.hSkip Ta.h0).image _ (return_continuous d a i).continuousOn
  have hKfill(i:Fin n):K i⊆filledJuliaSet d a:=(hLK i).trans (littleCycle_subset_filled hn La)
  have hMeet(i j:Fin n)(hij:i≠j):K i∩K j⊆{X (grp i)}:=by
    intro v hv
    rcases lt_or_gt_of_ne (fun e:i.val=j.val=>hij (Fin.ext e)) with h|h
    · exact mem_singleton_iff.2 ((hContact i j h j.isLt v hv).2.trans (hXR i))
    · obtain ⟨hdvd,he⟩:=hContact j i h i.isLt v ⟨hv.2,hv.1⟩
      obtain ⟨l,hl⟩:=hdvd
      have hEq:i.val=j.val+p*l:=by omega
      have hPer:f^[i.val] x=f^[j.val] x:=by rw [hEq,iterate_add_apply,iterate_mul,Function.iterate_fixed hx.periodic.2]
      exact mem_singleton_iff.2 (he.trans (hPer.symm.trans (hXR i)))
  have hQfill:MapsTo Q (⋃i:Fin n,K i) (filledJuliaSet d b):=
    fun v hv=>littleCycle_subset_filled hn Lb (hQbij.mapsTo (hUnion hv))
  have hQx(i:Fin n):Q (X (grp i))=Y (grp i):=by
    rw [←hXR i,←hYR i,hQIter x hxK i.val,hXY]
  have hθ(i:Fin n):phaseAngle (θ i)=(phaseAngle A)^(d^i.val):=by
    dsimp [θ];rw [←Nat.cast_pow,phaseAngle_pow]
  have hLandA(i:Fin n):θ i∈landingAngles d hd a (X (grp i)):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (θ i))) _ _
    rw [hθ,←hXR]
    exact image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle A) i.val hA
  have hLandB(i:Fin n):θ i∈landingAngles d hd b (Y (grp i)):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (θ i))) _ _
    rw [hθ,←hYR]
    exact image_ray_lands hd (globalChart d hd) hb.1 (norm_phaseAngle A) i.val hB
  have hRay(i:Fin n):∃s>0,∀t∈Ioo 0 s,
      C (grp i) (actualRay d hd a (phaseAngle (θ i)) t)=actualRay d hd b (phaseAngle (θ i)) t∧
      C (grp i)=ᶠ[𝓝 (actualRay d hd a (phaseAngle (θ i)) t)]canon d hd a b:=
    hRayAll (grp i) _ (hLandA i)
  have hPatch(i:Fin n):∃δ>0,∀v∈(K i\{X (grp i)})∩ball (X (grp i)) δ,
      C (grp i)=ᶠ[𝓝 v]D.J i:=by
    have he:groupIndex (grp i) (residueChild hx.1 i)=i:=groupIndex_residue hx.1 i
    have hp:=hPatchAll (grp i) (residueChild hx.1 i)
    rw [he] at hp
    exact hp
  let P:PhaseNetwork (ι:=Fin n) (γ:=Fin p) d hd a b:=
    {K:=K,hK:=hKM,hConn:=hKC,hFilled:=hKfill,group:=grp,x:=X,y:=Y,
     hxInj:=hXInj,hx:=fun i=>hXR i ▸ mem_image_of_mem _ hxK,hMeet:=hMeet,
     Q:=Q,hQinj:=hQbij.injOn.mono hUnion,hQfill:=hQfill,hQx:=hQx,
     H:=D.J,βH:=D.β,hH:=D.hJ,hHQ:=hHq,C:=C,βC:=β,hC:=hC,hCx:=hCX,
     hPatch:=hPatch,θ:=θ,hLand:=hLandA,hLand':=hLandB,hRay:=hRay}
  exact ⟨⟨P,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl,hθ,rfl,hQcont,hQbij,hQ0,hQstep,hQorbit⟩⟩

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSSatellitePhaseNetwork

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSSatelliteNetworkRigidityCore
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualAKLSSharedNormalizedCharts GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualAKLSCyclePhaseGerms GeneralMultibrot.ActualAKLSSatellitePhaseNetwork
open GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed GeneralMultibrot.ActualAKLSPhaseNetworkRigidityCore
open GeneralMultibrot.ActualAKLSContactModelAlignment GeneralMultibrot.ActualAKLSPhysicalModelQC
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualAKLSSatelliteNetworkRigidityCore
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 5500000

/- Exact original declaration: GeneralMultibrot.ActualAKLSSatelliteNetworkRigidityCore.actual_original_plane_satellite_terminal_of_model_QC_core -/
theorem actual_original_plane_satellite_terminal_of_model_QC_core {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (hSeed:PhaseNetworkSeedLaw (ι:=Fin (p*q)) (γ:=Fin p) hd)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)(haB:a∈frontier (multibrotSet d))
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (Pa:TrackedReturn d hd a p)(Pb:TrackedReturn d hd b p)
    {S:StrongPairedReturn d hd a b (p*q)}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hNestA:littleFill S.base.left.L⊆littleFill Pa.L)
    (hNestB:littleFill S.base.right.L⊆littleFill Pb.L)
    (hxK:x∈littleFill S.base.left.L)(hyK:y∈littleFill S.base.right.L)
    {A:ℝ}(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hQB:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {M:ℂ→ℂ}{bM:NoWanderingDomains.BeltramiCoeff}
    (hM:NoWanderingDomains.IsQCAnalytic M bM)(hM0:M 0=0)
    (hMC:∀z:ℂ,M (criticalIter d C.Ca.a z)=criticalIter d C.Cb.a (M z))
    {ω:ℂ}(hRay:∀w:ℂ,‖w‖=1→∀t>0,
      M (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a w t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (ω*w) t)
    (hLabels:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Hb m w=ω*P.Ha m w):a=b:=by
  obtain ⟨H,bH,hH,hH0,hImg,hEq,⟨U,hU,hUK,hConj⟩,hMark⟩:=
    actual_physical_return_comparison_of_model_QC hd ha hb C P hQA hQB hM hM0 hMC hRay hLabels
  have hpn:p<p*q:=by have e:=Nat.mul_le_mul_left p hq;have := hx.1;omega
  have hxNe:x≠C.x:=by
    intro he
    rw [he] at hx
    exact hpn.ne (hx.2.symm.trans C.hxP.2)
  have hyNe:y≠C.y:=by
    intro he
    rw [he] at hy
    exact hpn.ne (hy.2.symm.trans C.hyP.2)
  have hxFix:(criticalIter d a)^[p*q] x=x:=by
    rw [iterate_mul]
    exact Function.iterate_fixed hx.periodic.2 q
  have hyFix:(criticalIter d b)^[p*q] y=y:=by
    rw [iterate_mul]
    exact Function.iterate_fixed hy.periodic.2 q
  obtain ⟨v,w,hv,hw,hVW,hVLand,hWLand⟩:=
    actual_contact_model_phase_rotation hd ha hb C P hQA.1.1 hQB.1.1 hα hβ hInf hInG hLabels
      hxK hyK hxFix hyFix hxNe hyNe (norm_phaseAngle A) hAP hA hB
  have hW':Tendsto (rayPt (fun z=>globalChi d hd z.1 z.2) C.Cb.a w) (𝓝[>]0) (𝓝 (M (C.Ca.J x))):=by
    refine (hM.1.1.continuous.continuousAt.tendsto.comp hVLand).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht':0<t:=ht
    rw [hVW]
    exact hRay _ hv t ht'
  have hXY:C.Cb.J y=M (C.Ca.J x):=tendsto_nhds_unique hWLand hW'
  have hHx:H x=y:=hQB.1.1.injective ((hEq x).trans hXY.symm)
  obtain ⟨u,hu,v,hv,huv⟩:=C.hTwo
  obtain ⟨T,hT⟩:=exists_real_angle hu.1
  have hUL: u∈actualLandedPhases d hd b C.y:=C.hΘ ▸ hu
  have hTA:T∈landingAngles d hd a C.x:=by
    change Tendsto (rayPt _ a (phaseAngle T)) _ _
    rw [hT];exact hu.2
  have hTB:T∈landingAngles d hd b C.y:=by
    change Tendsto (rayPt _ b (phaseAngle T)) _ _
    rw [hT];exact hUL.2
  have hUphase:u∈physicalFullPulledPhases S.base.left 0 C.x:=mem_iUnion₂.2
    ⟨u,hu,hu.1,by simp,C.x,C.hxK,by simp,hu.2⟩
  obtain ⟨z,hz,hza,hzb⟩:=hMark 0 u hUphase
  have hZX:z=C.x:=tendsto_nhds_unique hza hu.2
  have hZY:H z=C.y:=tendsto_nhds_unique hzb hUL.2
  have hHZW:H C.x=C.y:=hZX ▸ hZY
  obtain ⟨D⟩:=actual_cycle_phase_germs hd S.base.hn S.base.left S.base.right hH hImg hU hUK hConj
  obtain ⟨N⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSSatellitePhaseNetwork.actual_satellite_phase_network hd hq ha hb hCut hx hy Pa Pb S.base.left S.base.right
    hNestA hNestB hxK hyK hA hB hAP hAM hH hH0 hHx hImg (fun v hv=>hConj v (hUK hv))
    C.hxP C.hyP C.hxK C.hyK hHZW hTA hTB D
  exact actual_original_plane_rigidity_of_satellite_network_core hd hq hSeed ha hb.1 haB hx S.base.left S.base.right hAP D N

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSSatelliteNetworkRigidityCore

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentOriginalPlaneCore
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualMarkedMixedPhysicalTower
open GeneralMultibrot.ActualSharedRelativeMixedEntryMarked
open GeneralMultibrot.ActualStrongPairedSatelliteCensus GeneralMultibrot.ActualMarkedMixedDividingCensus
open GeneralMultibrot.ActualAKLSIdentityDividingCensus GeneralMultibrot.ActualAKLSRecurrentInitialMixedAdapter
open GeneralMultibrot.ActualAKLSRecurrentBoundaryModelTransfer
open GeneralMultibrot.ActualAKLSPrimitiveNetworkRigidityCore GeneralMultibrot.ActualAKLSSatelliteNetworkRigidityCore
open GeneralMultibrot.ActualAKLSPhaseNetworkRigidityCore
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSRecurrentOriginalPlaneCore
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 6500000

/- Exact original declaration: GeneralMultibrot.ActualAKLSRecurrentOriginalPlaneCore.actual_recurrent_after_last_mixed_step_core -/
theorem actual_recurrent_after_last_mixed_step_core {d:ℕ}(hd:2≤d)
    (hSeed:∀n p:ℕ,PhaseNetworkSeedLaw (ι:=Fin n) (γ:=Fin p) hd)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)(haB:a∈frontier (multibrotSet d))
    {A B:MixedState d hd a b}(hStep:MarkedMixedNext A B)
    (C:SharedRelativeCharts B.2)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hAQC:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hBQC:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hαInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hβInf:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (W:ℕ→PrincipalState C 1 1)(hNext:∀i,PrincipalNext (W i) (W (i+1)))
    (hGrowth:∀i,(W 0).1+2*i≤(W i).1):a=b:=by
  obtain ⟨P,ζ,hζN,hζ,hLabels,M,bM,hM,hM0,hMC,hRay⟩:=
    GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentBoundaryModelTransfer.actual_recurrent_boundary_model_QC hd ha hb hCut haB C hAQC hBQC hα hβ hαInf hβInf W hNext hGrowth
  rcases hStep.2 with hPrim|hSat
  · obtain ⟨s,hs,C₀,T,hB,_⟩:=hPrim
    subst B
    have hRigid:PhysicalNetworkRigidityForFinitePhases hd:=by
      intro n a b ha hb haB P hAnchor0 hOrbit hNot hQ0 hQa hQConj next hNext hStep hPhase
      exact actual_original_plane_rigidity_of_phase_network_core ha hb haB (hSeed n n) P hAnchor0 hOrbit hNot hQ0 hQa hQConj next hNext hStep hPhase
    exact GeneralMultibrot.FullFiberSpecialized.ActualAKLSPrimitiveNetworkRigidityCore.actual_original_plane_primitive_terminal_of_model_QC_core hd hs hRigid ha hb hCut haB C₀ T C P
      hAQC hBQC hα hβ hαInf hβInf hM hM0 hMC hRay hLabels
  · obtain ⟨q,hq,hPer,hNestA,hNestB,x,hxK,y,hyK,hx,hy,θ,φ,hG,hG',hB1,hAP,hAM,hCritA,hCritB,hOppA,hOppB⟩:=hSat
    rcases B with ⟨n,S⟩
    change n=A.1*q at hPer
    subst n
    exact GeneralMultibrot.FullFiberSpecialized.ActualAKLSSatelliteNetworkRigidityCore.actual_original_plane_satellite_terminal_of_model_QC_core hd hq (hSeed (A.1*q) A.1) ha hb hCut haB hx hy
      A.2.base.left A.2.base.right C P hNestA hNestB hxK hyK hG.1 hG'.1 hAP hAM
      hAQC hBQC hα hβ hαInf hβInf hM hM0 hMC hRay hLabels

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentOriginalPlaneCore

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentOriginalPlaneCore
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualMarkedMixedPhysicalTower
open GeneralMultibrot.ActualSharedRelativeMixedEntryMarked
open GeneralMultibrot.ActualStrongPairedSatelliteCensus GeneralMultibrot.ActualMarkedMixedDividingCensus
open GeneralMultibrot.ActualAKLSIdentityDividingCensus GeneralMultibrot.ActualAKLSRecurrentInitialMixedAdapter
open GeneralMultibrot.ActualAKLSRecurrentBoundaryModelTransfer
open GeneralMultibrot.ActualAKLSPrimitiveNetworkRigidityCore GeneralMultibrot.ActualAKLSSatelliteNetworkRigidityCore
open GeneralMultibrot.ActualAKLSPhaseNetworkRigidityCore
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSRecurrentOriginalPlaneCore
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 6500000

/- Exact original declaration: GeneralMultibrot.ActualAKLSRecurrentOriginalPlaneCore.actual_recurrent_principal_original_parameter_rigidity_core -/
theorem actual_recurrent_principal_original_parameter_rigidity_core {d:ℕ}(hd:2≤d)
    (hSeed:∀n p:ℕ,PhaseNetworkSeedLaw (ι:=Fin n) (γ:=Fin p) hd)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (haB:a∈frontier (multibrotSet d))(hbB:b∈frontier (multibrotSet d))
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (V:ℕ→MixedState d hd a b)(hV:(V 0).1=1)
    (hFillA:littleFill (V 0).2.base.left.L=filledJuliaSet d a)
    (hFillB:littleFill (V 0).2.base.right.L=filledJuliaSet d b)
    (m:ℕ)(hStep:∀i<m,DividingMixedNext (V i) (V (i+1)))
    (C:SharedRelativeCharts (V m).2)(hMain:MainIdentity (V m) C)
    (bA bB:NoWanderingDomains.BeltramiCoeff)(α β:ℂ)
    (hAQC:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hBQC:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    (hα:α≠0)(hβ:β≠0)
    (hαInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hβInf:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (T:PrincipalState C 1 1)(hEntry:EntryStage T)
    (hFailure:Nonempty (ModelSatelliteTestFailure C))
    (W:ℕ→PrincipalState C 1 1)(hW:W 0=T)(hNext:∀i,PrincipalNext (W i) (W (i+1)))
    (hGrowth:∀i,T.1+2*i≤(W i).1):a=b:=by
  rw [←hW] at hGrowth
  cases m with
  | zero=>
    exact GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentEndpointBundle.actual_recurrent_initial_mixed_state_parameter_rigidity hd ha hb hCut haB (V 0) hV hFillA hFillB
      C hMain hAQC hBQC hα hβ hαInf hβInf W hNext hGrowth
  | succ m=>
    exact GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentOriginalPlaneCore.actual_recurrent_after_last_mixed_step_core hd hSeed ha hb hCut haB (hStep m (Nat.lt_succ_self m)).1
      C hAQC hBQC hα hβ hαInf hβInf W hNext hGrowth

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentOriginalPlaneCore

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentOriginalPlane
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualMarkedMixedPhysicalTower
open GeneralMultibrot.ActualSharedRelativeMixedEntryMarked
open GeneralMultibrot.ActualStrongPairedSatelliteCensus GeneralMultibrot.ActualMarkedMixedDividingCensus
open GeneralMultibrot.ActualAKLSIdentityDividingCensus GeneralMultibrot.ActualAKLSRecurrentInitialMixedAdapter
open GeneralMultibrot.ActualAKLSRecurrentBoundaryModelTransfer
open GeneralMultibrot.ActualAKLSPrimitiveNetworkRigidityCore GeneralMultibrot.ActualAKLSSatelliteNetworkRigidityCore
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSRecurrentOriginalPlaneCore GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
open GeneralMultibrot.ActualAKLSRecurrentOriginalPlane
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2000000

/- Exact original declaration: GeneralMultibrot.ActualAKLSRecurrentOriginalPlane.actual_recurrent_principal_original_parameter_rigidity -/
theorem actual_recurrent_principal_original_parameter_rigidity {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (haB:a∈frontier (multibrotSet d))(hbB:b∈frontier (multibrotSet d))
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (V:ℕ→MixedState d hd a b)(hV:(V 0).1=1)
    (hFillA:littleFill (V 0).2.base.left.L=filledJuliaSet d a)
    (hFillB:littleFill (V 0).2.base.right.L=filledJuliaSet d b)
    (m:ℕ)(hStep:∀i<m,DividingMixedNext (V i) (V (i+1)))
    (C:SharedRelativeCharts (V m).2)(hMain:MainIdentity (V m) C)
    (bA bB:NoWanderingDomains.BeltramiCoeff)(α β:ℂ)
    (hAQC:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hBQC:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    (hα:α≠0)(hβ:β≠0)
    (hαInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hβInf:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (T:PrincipalState C 1 1)(hEntry:EntryStage T)
    (hFailure:Nonempty (ModelSatelliteTestFailure C))
    (W:ℕ→PrincipalState C 1 1)(hW:W 0=T)(hNext:∀i,PrincipalNext (W i) (W (i+1)))
    (hGrowth:∀i,T.1+2*i≤(W i).1):a=b:=by
  exact GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentOriginalPlaneCore.actual_recurrent_principal_original_parameter_rigidity_core hd
    (fun _ _ {_ _} ha hb P=>actual_phase_network_seed ha hb P) ha hb haB hbB hCut V hV hFillA hFillB m hStep C hMain
    bA bB α β hAQC hBQC hα hβ hαInf hβInf T hEntry hFailure W hW hNext hGrowth

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentOriginalPlane

namespace GeneralMultibrot.FullFiberSpecialized.ActualRelativePhysicalPuzzleTransfer
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualCompactRayGraphPairCriterion
open GeneralMultibrot.ActualCompactPairSide GeneralMultibrot.ActualIntrinsicSameSide
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCommonRayPairOrbitTransfer
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualPairedRelativePuzzleComponents
open GeneralMultibrot.ActualRelativeSlitGraph GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualRelativeFirstKingdom GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3000000

/- Exact original declaration: GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer.actual_shared_relative_physical_itinerary -/
theorem actual_shared_relative_physical_itinerary {d n:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(m:ℕ){R:ℝ}(hR:0<R):
    ∃X:Set ℂ,X.Finite∧X=physicalFullPulledPhases S.base.left m C.x∧
      ∀k l:ℕ,criticalOrbit d a (n*l)∈connectedComponentIn (puzzleRegion hd a X 1) (criticalOrbit d a (n*k))↔
        criticalOrbit d C.Ca.a l∈connectedComponentIn (puzzleRegion hd C.Ca.a
          (pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))) R) (criticalOrbit d C.Ca.a k):=by
  obtain ⟨M,hM⟩:=GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeChartSelection.actual_shared_relative_puzzle_marking hd ha hb hCut C m
  exact ⟨M.X,M.Fin,M.Xleft,fun k l=>(actual_left_slit_physical_component hd ha M hM k l).trans
    (actual_normalized_critical_puzzle_height hd C.Ca.ha C.hxMod m k l one_pos hR)⟩

end GeneralMultibrot.FullFiberSpecialized.ActualRelativePhysicalPuzzleTransfer

namespace GeneralMultibrot.FullFiberSpecialized.ActualRelativePhysicalPuzzleTransfer
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualCompactRayGraphPairCriterion
open GeneralMultibrot.ActualCompactPairSide GeneralMultibrot.ActualIntrinsicSameSide
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCommonRayPairOrbitTransfer
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualPairedRelativePuzzleComponents
open GeneralMultibrot.ActualRelativeSlitGraph GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualRelativeFirstKingdom GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3000000

/- Exact original declaration: GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer.actual_terminal_relative_nonreturn_excludes_multiples -/
theorem actual_terminal_relative_nonreturn_excludes_multiples {d n:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(m:ℕ){R:ℝ}(hR:0<R)
    (hNo:∀ j : ℕ, 0 < j → criticalOrbit d C.Ca.a j ∉ centralPiece hd C.Ca.a (C.Ca.J C.x) R m):
    ∃X:Set ℂ,X.Finite∧X⊆pulledPhases d (n*m) (actualLandedPhases d hd a C.x)∧
      ∀j:ℕ,0 < j → criticalOrbit d a (n*j)∉connectedComponentIn (puzzleRegion hd a X 1) 0:=by
  obtain ⟨X,hX,hEq,hIt⟩:=GeneralMultibrot.FullFiberSpecialized.ActualRelativePhysicalPuzzleTransfer.actual_shared_relative_physical_itinerary hd ha hb hCut C m (show 0<R/(d:ℝ)^m by positivity)
  refine ⟨X,hX,?_,?_⟩
  · intro u hu
    rw [hEq] at hu
    obtain ⟨v,hv,hunit,hpow,_⟩:=mem_iUnion₂.1 hu
    exact ⟨hunit,hpow.symm ▸ hv⟩
  · intro j hj h
    have hm:= (hIt 0 j).1 (by simpa only [Nat.mul_zero,criticalOrbit_zero] using h)
    exact hNo j hj (by simpa only [centralPiece,criticalOrbit_zero] using hm)

end GeneralMultibrot.FullFiberSpecialized.ActualRelativePhysicalPuzzleTransfer

namespace GeneralMultibrot.FullFiberSpecialized.ActualFinitePrefixDividingNonreturn
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualMarkedMixedResidueCensus
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualFinitePrefixAbsoluteNonreturn GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualMarkedMixedDividingCensus
open GeneralMultibrot.ActualFinitePrefixDividingNonreturn
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2600000

/- Exact original declaration: GeneralMultibrot.ActualFinitePrefixDividingNonreturn.actual_finite_prefix_dividing_nonreturn -/
theorem actual_finite_prefix_dividing_nonreturn {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (V:ℕ→MixedState d hd a b)(hV:(V 0).1=1)(m:ℕ)
    (hSteps:∀i<m,DividingMixedNext (V i) (V (i+1)))
    {C:SharedRelativeCharts (V m).2}{R R':ℝ}(T:PrincipalState C R R')(hR:0<R)
    (hNo:NoReturnAt T):
    ∃D Q:ℕ,0<Q∧∀j:ℕ,0<j→
      criticalOrbit d a j∉connectedComponentIn (puzzleRegion hd a (pulledPhases d D (dividingPhases d hd a Q)) 1) 0:=by
  obtain ⟨D,Q,hQ,hOld⟩:=prefix_dividing_excludes_nondisible hd ha V hV m hSteps
  obtain ⟨X,hX,hSub,hEx⟩:=GeneralMultibrot.FullFiberSpecialized.ActualRelativePhysicalPuzzleTransfer.actual_terminal_relative_nonreturn_excludes_multiples hd ha hb hCut C (T.1+1) hR hNo.1
  have hPeriod:X⊆pulledPhases d ((V m).1*(T.1+1)) (dividingPhases d hd a ((V m).1*C.q)):=phase_subset_dividing_of_portrait C hSub
  let D':=max D ((V m).1*(T.1+1))
  let Q':=Q*((V m).1*C.q)
  have hQ':0<(V m).1*C.q:=Nat.mul_pos (V m).2.base.hn (by have:=C.hq;omega)
  have hOldSub:=pulled_dividing_mono hd ha (Nat.mul_pos hQ hQ') (show D≤D' from le_max_left _ _)
    (show Q∣Q' from ⟨(V m).1*C.q,rfl⟩)
  have hNewSub:X⊆pulledPhases d D' (dividingPhases d hd a Q'):=hPeriod.trans
    (pulled_dividing_mono hd ha (Nat.mul_pos hQ hQ') (le_max_right _ _) (show (V m).1*C.q∣Q' from ⟨Q,by simp [Q',Nat.mul_comm]⟩))
  refine ⟨D',Q',Nat.mul_pos hQ hQ',?_⟩
  intro j hj h
  by_cases hDiv:(V m).1∣j
  · obtain ⟨k,hk⟩:=hDiv
    have hk0:0<k:=by by_contra! hz;rw [Nat.eq_zero_of_le_zero hz,Nat.mul_zero] at hk;omega
    have hh:criticalOrbit d a ((V m).1*k)∈connectedComponentIn (puzzleRegion hd a X 1) 0:=by
      rw [←hk]
      exact connectedComponentIn_mono 0 (puzzle_phase_subset hd hNewSub le_rfl) h
    exact hEx k hk0 hh
  · exact hOld j hDiv (connectedComponentIn_mono 0 (puzzle_phase_subset hd hOldSub le_rfl) h)

end GeneralMultibrot.FullFiberSpecialized.ActualFinitePrefixDividingNonreturn

namespace GeneralMultibrot.FullFiberSpecialized.ActualParameterPuzzleNest
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualParameterPuzzleGeometry GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualCommonInitialPortrait
open GeneralMultibrot.ActualParameterPuzzleNest
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 1800000

/- Exact original declaration: GeneralMultibrot.ActualParameterPuzzleNest.actual_parameter_nest_continuum -/
theorem actual_parameter_nest_continuum {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hA:A⊆eventualPhaseSet d 0 q)(hF:MapsTo (fun z:ℂ=>z^d) A A)
    {R:ℝ}(hR:0<R){a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b):
    let K:=⋂n:ℕ,closure (parameterPiece E A R a n)
    IsCompact K∧IsConnected K∧K⊆multibrotSet d∧a∈K∧b∈K:=by
  let T:ℕ → Set ℂ:=fun n=>closure (parameterPiece E A R a n)
  let K:=⋂n:ℕ,T n
  have hT:Antitone T:=fun i j hij=>closure_mono (actual_parameterPiece_antitone hd E hF hR a hij)
  have hTc(n:ℕ):IsCompact (T n):=(actual_parameterPiece_geometry hd hq E hE hA hR ha n).2.2.2.1
  have haT(n:ℕ):a∈T n:=subset_closure (actual_parameterPiece_geometry hd hq E hE hA hR ha n).1
  have hbT(n:ℕ):b∈T n:=subset_closure (GeneralMultibrot.FullFiberSpecialized.ActualParameterPuzzleNest.actual_indistinguishable_parameter_piece_mem hd hq E hE
    (pulledPhases_eventual hA) (by positivity:0<R/(d:ℝ)^n) ha hb hCut)
  have hC:IsCompact K:=(hTc 0).of_isClosed_subset (isClosed_iInter fun n=>(hTc n).isClosed) (iInter_subset T 0)
  have hConn:IsConnected K:=TauCeti.isConnected_iInter_of_directed hT.directed_ge
    (fun n=>⟨a,haT n⟩) hTc (fun n=>isPreconnected_connectedComponentIn.closure)
  have hKM:K⊆multibrotSet d:=by
    intro c hc
    by_contra hOut
    have hG:0<greenPotential d c 0:=greenPotential_pos_of_not_mem hd hOut
    have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
    obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (R/greenPotential d c 0) hdR
    have hBound:greenPotential d c 0≤R/(d:ℝ)^n:=
      (actual_parameterPiece_geometry hd hq E hE hA hR ha n).2.2.2.2 (mem_iInter.1 hc n)
    have h1:greenPotential d c 0*(d:ℝ)^n≤R:=(le_div_iff₀ (by positivity)).1 hBound
    have h2:R<(d:ℝ)^n*greenPotential d c 0:=(div_lt_iff₀ hG).1 hn
    nlinarith
  exact ⟨hC,hConn,hKM,mem_iInter.2 haT,mem_iInter.2 hbT⟩

end GeneralMultibrot.FullFiberSpecialized.ActualParameterPuzzleNest

namespace GeneralMultibrot.FullFiberSpecialized.ActualFinitePrefixParameterRigidity
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualParameterPuzzleNest GeneralMultibrot.ActualParameterPuzzleGeometry
open GeneralMultibrot.ActualMultiStarInteriorExhaustion GeneralMultibrot.ActualMultiNonreturnRepellingTransfer
open GeneralMultibrot.ActualMultiParameterFiberInfiniteOrbit GeneralMultibrot.ActualMultiNonreturnParameterRingRigidity
open GeneralMultibrot.ActualDividingBaseRootOff GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualMultiStarMarks GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualMultiStarTrimmedGraph
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PeriodicParameterLanding
open GeneralMultibrot.ParabolicParameterPhaseExact GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualFinitePrefixDividingNonreturn GeneralMultibrot.ActualMarkedMixedDividingCensus
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualFinitePrefixParameterRigidity
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3500000

/- Exact original declaration: GeneralMultibrot.ActualFinitePrefixParameterRigidity.actual_multistar_nonreturn_pair_eq -/
theorem actual_multistar_nonreturn_pair_eq {d Q N:ℕ}(hd:2 ≤ d)(hQ:0 < Q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c){a b:ℂ}(ha:a∈RepellingInfinite d)
    (hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {R:ℝ}(hR:0 < R)(hNo:∀i:ℕ,0 < i→criticalOrbit d a i∉multiPiece hd a Q R N 0):a=b:=by
  have hA:dividingPhases d hd a Q⊆eventualPhaseSet d 0 Q:=fun _ hu=>hu.1
  obtain ⟨_,_,_,_,hbK⟩:=GeneralMultibrot.FullFiberSpecialized.ActualParameterPuzzleNest.actual_parameter_nest_continuum hd hQ E hE hA (dividing_forward hd hQ ha)
    (by positivity:0 < R/(d:ℝ)) ha hb hCut
  have hEq:=actual_multistar_nonreturn_parameter_nest_singleton hd hQ E hE ha hR hNo
  exact (mem_singleton_iff.1 (hEq ▸ hbK)).symm

end GeneralMultibrot.FullFiberSpecialized.ActualFinitePrefixParameterRigidity

namespace GeneralMultibrot.FullFiberSpecialized.ActualFinitePrefixParameterRigidity
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualParameterPuzzleNest GeneralMultibrot.ActualParameterPuzzleGeometry
open GeneralMultibrot.ActualMultiStarInteriorExhaustion GeneralMultibrot.ActualMultiNonreturnRepellingTransfer
open GeneralMultibrot.ActualMultiParameterFiberInfiniteOrbit GeneralMultibrot.ActualMultiNonreturnParameterRingRigidity
open GeneralMultibrot.ActualDividingBaseRootOff GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualMultiStarMarks GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualMultiStarTrimmedGraph
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PeriodicParameterLanding
open GeneralMultibrot.ParabolicParameterPhaseExact GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualFinitePrefixDividingNonreturn GeneralMultibrot.ActualMarkedMixedDividingCensus
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualFinitePrefixParameterRigidity
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3500000

/- Exact original declaration: GeneralMultibrot.ActualFinitePrefixParameterRigidity.actual_finite_prefix_terminal_nonreturn_pair_eq -/
theorem actual_finite_prefix_terminal_nonreturn_pair_eq {d:ℕ}(hd:2 ≤ d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (V:ℕ→MixedState d hd a b)(hV:(V 0).1=1)(m:ℕ)
    (hSteps:∀i < m,DividingMixedNext (V i) (V (i+1)))
    {C:SharedRelativeCharts (V m).2}{R R':ℝ}(T:PrincipalState C R R')(hR:0 < R)(hNo:NoReturnAt T):a=b:=by
  obtain ⟨D,Q,hQ,hAway⟩:=GeneralMultibrot.FullFiberSpecialized.ActualFinitePrefixDividingNonreturn.actual_finite_prefix_dividing_nonreturn hd ha hb hCut V hV m hSteps T hR hNo
  have hPow:0<(d:ℝ)^D:=by positivity
  apply GeneralMultibrot.FullFiberSpecialized.ActualFinitePrefixParameterRigidity.actual_multistar_nonreturn_pair_eq hd hQ E hE ha hb hCut hPow (N:=D)
  intro i hi
  unfold multiPiece multiRegion
  rw [div_self hPow.ne']
  exact hAway i hi

end GeneralMultibrot.FullFiberSpecialized.ActualFinitePrefixParameterRigidity

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13BoundedALOriginWithModelPhysicalTowers
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualALBoundedModelCellTower
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 5900000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_bounded_raw_tail_AL_origin_with_model_physical_towers -/
theorem actual_bounded_raw_tail_AL_origin_with_model_physical_towers {d bound:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (s:ℕ→PairState d hd a b)(hs:∀i,ActualSatelliteStep hd (s i) (s (i+1)))
    (j:ℕ)(C:SharedRelativeCharts (s (j+1)).2)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    (T₀:PhysicalTower d hd E a b (s 0).1)
    (hP₀:∀i,towerPeriod (s 0).1 T₀.q i=(s i).1)
    (hFillA₀:∀i,stageZeroSurvivor (T₀.stage i).S a=littleFill (s (i+1)).2.base.left.L)
    (hFillB₀:∀i,stageZeroSurvivor (T₀.stage i).S b=littleFill (s (i+1)).2.base.right.L)
    (hBound:∀i,T₀.q i≤bound):
    ∃O:ActualBoundedRawTailALOrigin (bound:=bound) (E:=E) s j C,
      ∃Ta:PhysicalTower d hd E C.Ca.a C.Ca.a 1,∃Tb:PhysicalTower d hd E C.Cb.a C.Cb.a 1,
        Ta.q=O.Ua.relative∧Tb.q=O.Ub.relative∧
        (∀n,HEq (Ta.stage n).S (O.Ua.S n))∧∀n,HEq (Tb.stage n).S (O.Ub.S n):=by
  classical
  obtain ⟨T,hQ,_,_,Ra,Rb,hPeriod,hRa,hRb,hNestA,hNestB,hFa,hFb⟩:=
    actual_raw_tail_retains_given_physical_tower s hs T₀ hP₀ hFillA₀ hFillB₀ (j+1)
  have hTBound(i:ℕ):T.q i≤bound:=by rw[hQ];exact hBound (j+1+i)
  have hA0:littleFill (Ra 0).L=littleFill (s (j+1)).2.base.left.L:=by simpa only[Nat.add_zero] using hRa 0
  have hB0:littleFill (Rb 0).L=littleFill (s (j+1)).2.base.right.L:=by simpa only[Nat.add_zero] using hRb 0
  obtain ⟨Ua,Ub,hPA,hPB,hQA,hQB,hIA,hIB,Ma,Mb,hMqa,hMqb,hMsa,hMsb⟩:=
    actual_fixed_models_with_physical_links_from_one_paired_physical_tail_shrunk hd (s (j+1)).2.base.hn E hE ha hb T hTBound
      C.Ca C.Cb Ja Jb hJa hJb Ra Rb hA0 hB0 hNestA hNestB hFa hFb
  obtain ⟨Sa,Aa,hBaseA,hNextA,hAnchorA⟩:=actual_bounded_model_cell_tower_exact_anchor Ua hE C.Ca.ha (show (0:ℝ)<1 by norm_num)
  obtain ⟨Sb,Ab,hBaseB,hNextB,hAnchorB⟩:=actual_bounded_model_cell_tower_exact_anchor Ub hE C.Cb.ha (show (0:ℝ)<1 by norm_num)
  let O:ActualBoundedRawTailALOrigin (bound:=bound) (E:=E) s j C:=
    ⟨T,Ra,Rb,hPeriod,hRa,hRb,hA0,hB0,hNestA,hNestB,hFa,hFb,hTBound,
    Ua,Ub,hPA,hPB,hQA,hQB,hIA,hIB,Sa,Sb,Aa,Ab,hBaseA,hBaseB,hNextA,hNextB,hAnchorA,hAnchorB⟩
  exact ⟨O,Ma,Mb,hMqa,hMqb,hMsa,hMsb⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13BoundedALOriginWithModelPhysicalTowers

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSSharedNormalizedCharts
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCommonInitialPortrait GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualHybridChildSurvivorCharacterization
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualIntrinsicDividerCharacteristic GeneralMultibrot.ActualHybridIntrinsicDivider
open GeneralMultibrot.ActualLiftSatelliteModelSurvivors GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualPairedSatelliteLift GeneralMultibrot.ActualSuppliedChartCommonCharacteristic
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualRelativeSlitGraph
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRelativeProtectedMarkPiece GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSGlobalHybridChart
open Bornology
open GeneralMultibrot.ActualAKLSSharedNormalizedCharts
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualAKLSSharedNormalizedCharts.actual_shared_relative_charts_of_supplied_models -/
theorem actual_shared_relative_charts_of_supplied_models {d n:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (Sfull:StrongPairedReturn d hd a b n)
    (Ca0:ModelChart Sfull.base.left)(Cb0:ModelChart Sfull.base.right):
    ∃C:SharedRelativeCharts Sfull,C.Ca=Ca0∧C.Cb=Cb0:=by
  classical
  let S:=Sfull.base
  let La:=S.left.L
  let Lb:=S.right.L
  obtain ⟨a',ha',Ja,Va,hJa0,hJac,hJai,hVao,hKaVa,hVaU,hConja,hImga,hOpena⟩:=Ca0
  obtain ⟨b',hb',Jb,Vb,hJb0,hJbc,hJbi,hVbo,hKbVb,hVbU,hConjb,hImgb,hOpenb⟩:=Cb0
  obtain ⟨x,hxK,hx,hJx,hDiv⟩:=actual_tracked_return_has_intrinsic_divider hd S.hn ha ha' S.left
    hJac hJai hVao hKaVa hVaU hConja hImga
  have hAvoidA:=actual_return_orbit_avoids_periodic ha hx.periodic
  obtain ⟨q,hq,Ha,A,B,P,Q,hBij,hPhase,hG,hB1,hAP,hAM,hCrit,hPQ,hQ1,hEnds,hSel,ha'S,hRep,Pper,Pmin,hRec,hOpp⟩:=
    actual_intrinsic_divider_selects_characteristic hd S.hn ha.1 ha'.1 La S.left.h0 hxK
      hx (ha.2.1 x n hx.periodic) hJa0 hJac hJai hOpena hImga hVao hKaVa hVaU hConja hJx hDiv hAvoidA
  have hnq:0<n*q:=Nat.mul_pos S.hn (by omega)
  have hA:phaseAngle A∈eventualPhaseSet d 0 (n*q):=⟨norm_phaseAngle A,by simpa using hAP⟩
  have hBP:(phaseAngle B)^(d^(n*q))=phaseAngle B:=
    periodic_anchor_forces_every_landing_phase hd ha.1 hx (norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 x n hx.periodic)).ne'))
      hnq (norm_phaseAngle A) (norm_phaseAngle B) hG.1 hG.2.1 hAP
  have hB:phaseAngle B∈eventualPhaseSet d 0 (n*q):=⟨norm_phaseAngle B,by simpa using hBP⟩
  obtain ⟨y,hAb,hBb⟩:ActualColand d hd b (phaseAngle A) (phaseAngle B):=
    (GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd hnq hA hB ha hb hCut).1 ⟨x,hG.1,hG.2.1⟩
  obtain ⟨hy,hPortrait,hFull,_⟩:=GeneralMultibrot.FullFiberSpecialized.ActualPairedSatelliteState.actual_common_full_periodic_portrait hd hnq ha hb hCut hx hA hG.1 hAb
  have hyK:y∈littleFill Lb:=S.higherMarkTransfer hnq le_rfl hA hx hG.1 hAb hxK
  have hG':NextGap (landingAngles d hd b y) A B:=hPortrait ▸ hG
  have hSide(j:ℕ):((criticalIter d a)^[n])^[j] 0∈gapSector hd a x A B↔
    ((criticalIter d b)^[n])^[j] 0∈gapSector hd b y A B:=
    GeneralMultibrot.FullFiberSpecialized.ActualCommonRayPairOrbitTransfer.actual_shared_ray_pair_returnOrbit_side hd hnq ha hb hCut hG.2.2.1 hB1 hG.1 hG.2.1 hG'.1 hG'.2.1 hA hB n j
  have hCritB:(criticalIter d b)^[n] 0∈gapSector hd b y A B:=by
    have h:=hSide 1
    simpa only [iterate_one] using h.1 (by simpa only [iterate_one] using hCrit)
  have hA1:phaseAngle (A+1)=phaseAngle A:=by simpa using phaseAngle_add_int A 1
  have hA1a:A+1∈landingAngles d hd a x:=by simpa using landingAngles_add_int hG.1 1
  have hA1b:A+1∈landingAngles d hd b y:=by simpa using landingAngles_add_int hG'.1 1
  have hA1E:phaseAngle (A+1)∈eventualPhaseSet d 0 (n*q):=hA1.symm ▸ hA
  have hOppB:((criticalIter d b)^[n])^[q] 0∈gapSector hd b y B (A+1):=
    (GeneralMultibrot.FullFiberSpecialized.ActualCommonRayPairOrbitTransfer.actual_shared_ray_pair_returnOrbit_side hd hnq ha hb hCut hB1 (by linarith [hG.2.2.1]:A+1<B+1)
      hG.2.1 hA1a hG'.2.1 hA1b hB hA1E n q).1 hOpp
  have hAvoidB:=actual_return_orbit_avoids_periodic hb hy.periodic
  obtain ⟨Hb,P',Q',hBij',hCard',hPhase',hPQ',hQ1',hEnds',hSel',hb'S,hRep',Pper',Pmin',hRec',hOpp'⟩:=
    actual_supplied_chart_common_characteristic hd S.hn hq hb.1 hb'.1 Lb S.right.h0 hyK
      hy (hb.2.1 y n hy.periodic) hJb0 hJbc hJbi hOpenb hImgb hVbo hKbVb hVbU hConjb
      hG' hB1 hAP hAM hCritB hOppB hAvoidB

  let Ca:ModelChart Sfull.base.left:=⟨a',ha',Ja,Va,hJa0,hJac,hJai,hVao,hKaVa,hVaU,hConja,hImga,hOpena⟩
  let Cb:ModelChart Sfull.base.right:=⟨b',hb',Jb,Vb,hJb0,hJbc,hJbi,hVbo,hKbVb,hVbU,hConjb,hImgb,hOpenb⟩
  have hΘ:actualLandedPhases d hd a x=actualLandedPhases d hd b y:=by
    ext u
    constructor
    · intro hu
      obtain ⟨t,ht⟩:=exists_real_angle hu.1
      have he:t∈landingAngles d hd a x:=by
        change Tendsto (rayPt _ a (phaseAngle t)) _ _
        rw [ht];exact hu.2
      have hB:t∈landingAngles d hd b y:=hPortrait ▸ he
      refine ⟨hu.1,?_⟩
      change Tendsto (rayPt _ b u) _ _
      rw [←ht];exact hB
    · intro hu
      obtain ⟨t,ht⟩:=exists_real_angle hu.1
      have he:t∈landingAngles d hd b y:=by
        change Tendsto (rayPt _ b (phaseAngle t)) _ _
        rw [ht];exact hu.2
      have hB:t∈landingAngles d hd a x:=hPortrait.symm ▸ he
      refine ⟨hu.1,?_⟩
      change Tendsto (rayPt _ a u) _ _
      rw [←ht];exact hB
  have hPer(u:ℂ)(hu:u∈actualLandedPhases d hd a x):u^(d^(n*q))=u:=by simpa using (hFull hu).2
  have hNe:=ActualCharacteristicGapWidth.phaseAngle_ne_of_strict_turn hG.2.2.1 hB1
  have hTwo:∃u∈actualLandedPhases d hd a x,∃v∈actualLandedPhases d hd a x,u≠v:=
    ⟨phaseAngle A,⟨norm_phaseAngle A,hG.1⟩,phaseAngle B,⟨norm_phaseAngle B,hG.2.1⟩,hNe⟩
  have hModPerA:ExactPeriodicPoint d Ca.a (Ca.J x) 1:=by
    apply exact_fixed
    change criticalIter d a' (Ja x)=Ja x
    have e:(criticalIter d a)^[n] x=x:=hx.periodic.2
    rw [←hConja x (hKaVa hxK),e]
  have hModPerB:ExactPeriodicPoint d Cb.a (Cb.J y) 1:=by
    apply exact_fixed
    change criticalIter d b' (Jb y)=Jb y
    have e:(criticalIter d b)^[n] y=y:=hy.periodic.2
    rw [←hConjb y (hKbVb hyK),e]
  have hDivB:∃u∈actualLandedPhases d hd Cb.a (Cb.J y),∃v∈actualLandedPhases d hd Cb.a (Cb.J y),u≠v:=
    ⟨Hb (phaseAngle A),hBij'.mapsTo ⟨norm_phaseAngle A,hG'.1⟩,Hb (phaseAngle B),hBij'.mapsTo ⟨norm_phaseAngle B,hG'.2.1⟩,
      (fun e=>hNe (hBij'.injOn ⟨norm_phaseAngle A,hG'.1⟩ ⟨norm_phaseAngle B,hG'.2.1⟩ e))⟩

  exact ⟨⟨Ca,Cb,x,y,q,hq,hxK,hyK,hx,hy,hModPerA,hModPerB,hDiv,hDivB,hΘ,hPer,hTwo,Ha,Hb,hBij,hBij',
    fun u hu=>(hPhase u hu).2,fun u hu=>(hPhase' u hu).2⟩,rfl,rfl⟩

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSSharedNormalizedCharts

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSPeriodOneIdentity
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualAKLSSharedNormalizedCharts GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualAKLSPeriodOneIdentity
open GeneralMultibrot.FullFiberCanonicalPair


/- Exact original declaration: GeneralMultibrot.ActualAKLSPeriodOneIdentity.actual_period_one_identity_shared_charts -/
theorem actual_period_one_identity_shared_charts {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (S:StrongPairedReturn d hd a b 1)
    (hA:littleFill S.base.left.L=filledJuliaSet d a)
    (hB:littleFill S.base.right.L=filledJuliaSet d b):
    ∃C:SharedRelativeCharts S,
      C.Ca.a=a∧C.Cb.a=b∧C.Ca.J=id∧C.Cb.J=id∧
      ∃bA bB:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic C.Ca.J bA∧NoWanderingDomains.IsQCAnalytic C.Cb.J bB∧
        Tendsto (fun z:ℂ=>C.Ca.J z/z) (Bornology.cobounded ℂ) (𝓝 1)∧
        Tendsto (fun z:ℂ=>C.Cb.J z/z) (Bornology.cobounded ℂ) (𝓝 1):=by
  let Ca:=actual_identity_model_chart ha S.base.left hA
  let Cb:=actual_identity_model_chart hb S.base.right hB
  obtain ⟨C,hCa,hCb⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSSharedNormalizedCharts.actual_shared_relative_charts_of_supplied_models hd ha hb hCut S Ca Cb
  have hIdA:C.Ca.J=id:=by rw [hCa];rfl
  have hIdB:C.Cb.J=id:=by rw [hCb];rfl
  obtain ⟨b0,hb0⟩:=qc_affine (a:=1) one_ne_zero 0
  have hQ:NoWanderingDomains.IsQCAnalytic (id:ℂ→ℂ) b0:=by
    change NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>z) b0
    simpa using hb0
  have hInf:Tendsto (fun z:ℂ=>id z/z) (Bornology.cobounded ℂ) (𝓝 1):=
    tendsto_const_nhds.congr' (eventually_ne_zero_cobounded.mono fun z hz=>(div_self hz).symm)
  exact ⟨C,by rw [hCa];rfl,by rw [hCb];rfl,hIdA,hIdB,b0,b0,hIdA.symm ▸ hQ,hIdB.symm ▸ hQ,
    hIdA.symm ▸ hInf,hIdB.symm ▸ hInf⟩

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSPeriodOneIdentity

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSSharedNormalizedChartsExactAE
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCommonInitialPortrait GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualHybridChildSurvivorCharacterization
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualIntrinsicDividerCharacteristic GeneralMultibrot.ActualHybridIntrinsicDivider
open GeneralMultibrot.ActualLiftSatelliteModelSurvivors GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualPairedSatelliteLift GeneralMultibrot.ActualSuppliedChartCommonCharacteristic
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualRelativeSlitGraph
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRelativeProtectedMarkPiece GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSGlobalHybridChart
open Bornology
open GeneralMultibrot.ActualAKLSSharedNormalizedCharts
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualAKLSSharedNormalizedCharts.actual_shared_global_normalized_hybrid_charts_exists -/
theorem actual_shared_global_normalized_hybrid_charts_exists {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (S:StrongPairedReturn d hd a b n):
    ∃C:SharedRelativeCharts S,
      ∃bA bB:NoWanderingDomains.BeltramiCoeff,∃α β:ℂ,
      NoWanderingDomains.IsQCAnalytic C.Ca.J bA∧NoWanderingDomains.IsQCAnalytic C.Cb.J bB∧
      α≠0∧β≠0∧Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α)∧
      Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β)∧
      (∀ᵐ z:ℂ,z∈littleFill S.base.left.L→DifferentiableAt ℂ C.Ca.J z)∧
      (∀ᵐ z:ℂ,z∈littleFill S.base.right.L→DifferentiableAt ℂ C.Cb.J z):=by
  obtain ⟨Ca,bA,α,hCa,hα,hαInf,hHybridA⟩:=actual_global_normalized_model_chart_hybrid_exists hd S.base.hn ha S.base.left
  obtain ⟨Cb,bB,β,hCb,hβ,hβInf,hHybridB⟩:=actual_global_normalized_model_chart_hybrid_exists hd S.base.hn hb S.base.right
  obtain ⟨C,hC1,hC2⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSSharedNormalizedCharts.actual_shared_relative_charts_of_supplied_models hd ha hb hCut S Ca Cb
  exact ⟨C,bA,bB,α,β,hC1.symm ▸ hCa,hC2.symm ▸ hCb,hα,hβ,hC1.symm ▸ hαInf,hC2.symm ▸ hβInf,hC1.symm ▸ hHybridA,hC2.symm ▸ hHybridB⟩

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSSharedNormalizedChartsExactAE

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13AlignedMainIdentityHybridCharts
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualAKLSIdentityDividingCensus
open GeneralMultibrot.ActualAKLSPeriodOneIdentity GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualAKLSPhaseRotationRigidity GeneralMultibrot.ActualAKLSAlignedSharedCharts
open GeneralMultibrot.ActualAKLSRotateHybridChart GeneralMultibrot.ActualAKLSSharedNormalizedCharts
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 6000000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_main_identity_aligned_hybrid_charts -/
theorem actual_main_identity_aligned_hybrid_charts {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (A:MixedState d hd a b):
    ∃C:SharedRelativeCharts A.2,∃P:PhaseFamily C,MainIdentity A C∧
      (∀j w,w∈physicalFullPulledPhases A.2.base.left j C.x→P.Ha j w=P.Hb j w)∧
      ∃bA bB:NoWanderingDomains.BeltramiCoeff,∃α β:ℂ,
        NoWanderingDomains.IsQCAnalytic C.Ca.J bA∧NoWanderingDomains.IsQCAnalytic C.Cb.J bB∧
        α≠0∧β≠0∧Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α)∧
        Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β)∧
        (∀ᵐ z:ℂ,z∈littleFill A.2.base.left.L→DifferentiableAt ℂ C.Ca.J z)∧
        (∀ᵐ z:ℂ,z∈littleFill A.2.base.right.L→DifferentiableAt ℂ C.Cb.J z):=by
  classical
  rcases A with ⟨p,S⟩
  by_cases h:p=1∧littleFill S.base.left.L=filledJuliaSet d a∧littleFill S.base.right.L=filledJuliaSet d b
  · obtain ⟨hp,hA,hB⟩:=h
    subst p
    obtain ⟨C,hCa,hCb,hJA,hJB,bA,bB,hAQ,hBQ,hAi,hBi⟩:=
      GeneralMultibrot.FullFiberSpecialized.ActualAKLSPeriodOneIdentity.actual_period_one_identity_shared_charts hd ha hb hCut S hA hB
    obtain ⟨P⟩:=actual_phase_family_exists hd ha hb C
    have hAligned(j:ℕ)(w:ℂ)(hw:w∈physicalFullPulledPhases S.base.left j C.x):P.Ha j w=P.Hb j w:=by
      have hW:=((full_pulled_phases_membership ha.1 S.base.left j).1 hw).1
      have h₁:=P.HaLim j w hw
      have h₂:=P.HbLim j w hw
      rw[hCa,hJA] at h₁
      rw[hCb,hJB] at h₂
      have hE:(fun t=>globalPhi d hd a (id (rayPt (fun p=>globalChi d hd p.1 p.2) a w t)))=ᶠ[𝓝[>] (0:ℝ)]
          (fun t=>globalPhi d hd b (id (rayPt (fun p=>globalChi d hd p.1 p.2) b w t))) :=by
        filter_upwards[self_mem_nhdsWithin] with t ht
        simp only[id_eq]
        rw[ray_phi hd (globalChart d hd) ha.1 hW ht,ray_phi hd (globalChart d hd) hb.1 hW ht]
      exact tendsto_nhds_unique (h₁.congr' hE) h₂
    have hHA:∀ᵐ z:ℂ,z∈littleFill S.base.left.L→DifferentiableAt ℂ C.Ca.J z:=by
      rw[hJA];exact Filter.Eventually.of_forall fun _ _=>differentiableAt_id
    have hHB:∀ᵐ z:ℂ,z∈littleFill S.base.right.L→DifferentiableAt ℂ C.Cb.J z:=by
      rw[hJB];exact Filter.Eventually.of_forall fun _ _=>differentiableAt_id
    exact ⟨C,P,fun _ _ _=>⟨hCa,hCb,hJA,hJB⟩,hAligned,bA,bB,1,1,hAQ,hBQ,one_ne_zero,one_ne_zero,hAi,hBi,hHA,hHB⟩
  · obtain ⟨C,bA,bB,α,β,hAQ,hBQ,hα,hβ,hAi,hBi,hHA,hHB⟩:=
      GeneralMultibrot.FullFiberSpecialized.ActualAKLSSharedNormalizedChartsExactAE.actual_shared_global_normalized_hybrid_charts_exists hd ha hb hCut S
    obtain ⟨P⟩:=actual_phase_family_exists hd ha hb C
    obtain ⟨ζ,hζN,hζ,hLabels⟩:=actual_all_depth_model_phase_rotation hd ha hb C P
      hAQ.1.1 hBQ.1.1 hα hβ hAi hBi
    have hζ0:ζ≠0:=norm_ne_zero_iff.1 (hζN.trans_ne one_ne_zero)
    have hInv:(ζ⁻¹)^(d-1)=1:=by rw[inv_pow,hζ,inv_one]
    obtain ⟨D,Q,hDa,hDb,hDJ,hDx,hDy,hDq,hAligned⟩:=actual_phase_aligned_shared_models hd ha hb C P hζ hLabels hBQ.1.1
    have hAQ':NoWanderingDomains.IsQCAnalytic D.Ca.J bA:=by rw[hDa];exact hAQ
    have hRotChart:(rotatedModelChart hInv C.Cb).J=D.Cb.J:=by funext z;exact (hDJ z).symm
    obtain ⟨bB',hBQ'⟩:=actual_rotated_model_QC hInv C.Cb hBQ
    rw[hRotChart] at hBQ'
    have hAi':Tendsto (fun z:ℂ=>D.Ca.J z/z) (cobounded ℂ) (𝓝 α):=by rw[hDa];exact hAi
    have hBi':Tendsto (fun z:ℂ=>D.Cb.J z/z) (cobounded ℂ) (𝓝 (ζ⁻¹*β)):=by
      refine (hBi.const_mul (ζ⁻¹)).congr ?_
      intro z;rw[hDJ,mul_div_assoc]
    have hHA':∀ᵐ z:ℂ,z∈littleFill S.base.left.L→DifferentiableAt ℂ D.Ca.J z:=by rw[hDa];exact hHA
    have hHB':∀ᵐ z:ℂ,z∈littleFill S.base.right.L→DifferentiableAt ℂ D.Cb.J z:=by
      have hFn:D.Cb.J=fun z=>ζ⁻¹*C.Cb.J z:=funext hDJ
      rw[hFn]
      filter_upwards[hHB] with z hz hzK
      exact (hz hzK).const_mul _
    exact ⟨D,Q,fun hp hA hB=>False.elim (h ⟨hp,hA,hB⟩),hAligned,bA,bB',α,ζ⁻¹*β,
      hAQ',hBQ',hα,mul_ne_zero (inv_ne_zero hζ0) hβ,hAi',hBi',hHA',hHB'⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13AlignedMainIdentityHybridCharts

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13FiniteMultiStarComparison
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualMultiStarEscape
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualMultiStarPulledMotion GeneralMultibrot.ActualMultiStarGraph
open GeneralMultibrot.ActualMultiStarMarks GeneralMultibrot.ActualMultiStarGeometry
open GeneralMultibrot.ActualMultiStarTransportPieces GeneralMultibrot.ActualMultiNonreturnValueBranches
open GeneralMultibrot.ActualParameterPuzzleNest GeneralMultibrot.ActualParameterTransportPieces
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualAKLSMotionAnalyticQC GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 5200000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_finite_multistar_before_point_correction -/
theorem actual_finite_multistar_before_point_correction {d Q:ℕ}(hd:2≤d)(hQ:0<Q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b){R:ℝ}(hR:0<R)(n:ℕ):
    let A:=dividingPhases d hd a Q
    let V:=fun c:ℂ=>puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n)
    ∃H:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧
      (∀u:ℂ,‖u‖=1→∀t≥R,H (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u t)∧
      exactRayMark d hd a b (pulledPhases d n A) H∧
      H '' V a=V b∧
      ∀k:ℕ,0<k→H '' connectedComponentIn (V a) (criticalOrbit d a k)=
        connectedComponentIn (V b) (criticalOrbit d b k):=by
  intro A V
  have hA:A⊆eventualPhaseSet d 0 Q:=fun _ h=>h.1
  have hF:MapsTo (fun u:ℂ=>u^d) A A:=dividing_forward hd hQ ha
  let U:=fun j:ℕ=>parameterPiece E A (R/(d:ℝ)) a j
  have hUpos:0<R/(d:ℝ):=by positivity
  have hUb(j:ℕ):b∈U j:=
    GeneralMultibrot.FullFiberSpecialized.ActualParameterPuzzleNest.actual_indistinguishable_parameter_piece_mem hd hQ E hE (pulledPhases_eventual hA)
      (show 0<(R/(d:ℝ))/(d:ℝ)^j by positivity) ha hb hCut
  have hMono:Antitone U:=actual_parameterPiece_antitone hd E hF hUpos a
  have haUj(j:ℕ):a∈U j:=(actual_parameterPiece_geometry hd hQ E hE hA hUpos ha j).1
  obtain ⟨Y,hMotion⟩:=actual_multistar_pulled_motion hd hQ E hE ha hA hF hR
  obtain ⟨D,M,hGraph,hDyn,hMY,hRay,hHigh⟩:=hMotion n
  let H:=M.H (D.ψ b)
  obtain ⟨β,hβ,_⟩:=actual_slod_motion_analytic_QC M (mem_ball_zero_iff.1 (D.ψb.mapsTo (hUb n)))
  have hHigh'(u:ℂ)(hu:‖u‖=1)(t:ℝ)(ht:R≤t):
      H (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u t:=hHigh u hu t ht b (hUb n)
  have hExt:ExteriorMark d hd a b R H:=by
    intro z hz
    have hG:0<greenPotential d a z:=hR.trans hz
    obtain ⟨u,hu,hzRay⟩:=ActualFinitePuzzleSampleCompleteness.exists_actual_ray_of_positive_green hd ha.1 hG
    have hMap:H z=rayPt (fun p=>globalChi d hd p.1 p.2) b u (greenPotential d a z):=by
      exact (congrArg H hzRay.symm).trans (hHigh' u hu _ hz.le)
    refine ⟨?_,?_⟩
    · rw[hMap,ray_green hd (globalChart d hd) hb.1 hu hG]
      exact hG
    · have he:=congrArg (globalPhi d hd a) hzRay
      rw[ray_phi hd (globalChart d hd) ha.1 hu hG] at he
      rw[hMap,ray_phi hd (globalChart d hd) hb.1 hu hG,←he]
  have hBase:exactRayMark d hd a b A H:=by
    intro u hu t ht
    simpa only[UnbrokenPeriodicProfile.actualPeriodicRay,dif_pos hb.1,H] using hRay u hu t ht b (hUb n)
  have hGa(j:ℕ):multiPulledGraph hd A Q R Y.Y a j=
      (puzzleRegion hd a (pulledPhases d j A) (R/(d:ℝ)^j))ᶜ:=
    actual_multi_pulled_graph_base_eq hd ha.1 hA (fun u hu=>Y.land u hu a (haUj 0)) j
  have hGb(j:ℕ):multiPulledGraph hd A Q R Y.Y b j=
      (puzzleRegion hd b (pulledPhases d j A) (R/(d:ℝ)^j))ᶜ:=
    actual_multi_pulled_graph_base_eq hd hb.1 hA (fun u hu=>Y.land u hu b (hUb 0)) j
  have hConj:∀z∈completeRaySet hd a (pulledPhases d (n+1) A),
      criticalIter d b (H z)=H (criticalIter d a z):=by
    intro z hz
    apply hDyn z _ b (hUb n)
    rw[hGa]
    exact fun hp=>hp.2 hz
  have hAllRay:=actual_finite_graph_motion_exact_rays hd ha.1 hb.1 hF H.isHomeomorph hR hExt hBase hConj n (by omega)
  have hV:H '' V a=V b:=by
    have h:=hGraph n (by omega) b (hUb n)
    change H '' multiPulledGraph hd A Q R Y.Y a n=multiPulledGraph hd A Q R Y.Y b n at h
    rw[hGa,hGb,H.image_compl] at h
    exact compl_injective h
  refine ⟨H,β,hβ,hHigh',hAllRay,hV,?_⟩
  intro k hk
  let l:=k-1
  have hTransport:=actual_multistar_transport_component hd hQ E hE ha hA hF hR Y.periodic Y.land
    D M n l (hMono (by omega:n≤n+l)) (hGraph n (by omega))
  have hPre:=hTransport (hUb (n+l))
  have hExp:(criticalIter d b)^[l] b=criticalOrbit d b k:=by
    calc
      (criticalIter d b)^[l] b=(criticalIter d b)^[l] (criticalOrbit d b 1):=
        congrArg _ (criticalOrbit_one_of_pos (by omega:0<d) b).symm
      _=criticalOrbit d b k:=by simp only[criticalOrbit,←iterate_add_apply,show l+1=k by dsimp[l];omega]
  have hPre':H.symm (criticalOrbit d b k)∈connectedComponentIn (V a) (criticalOrbit d a k):=by
    simpa only[transportValue,H,hExp,multiOrbitPiece,multiPiece,multiRegion,A,V,show l+1=k by dsimp[l];omega] using hPre
  have hkV:criticalOrbit d a k∈V a:=multi_critical_orbit_mem_region hd hQ ha hR n k
  rw[H.image_connectedComponentIn hkV,hV]
  have hM:criticalOrbit d b k∈connectedComponentIn (V b) (H (criticalOrbit d a k)):=by
    have h:criticalOrbit d b k∈H '' connectedComponentIn (V a) (criticalOrbit d a k):=
      ⟨_,hPre',H.apply_symm_apply _⟩
    rwa[H.image_connectedComponentIn hkV,hV] at h
  exact connectedComponentIn_eq hM

end GeneralMultibrot.FullFiberSpecialized.ActualB13FiniteMultiStarComparison

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13SelectedOriginalQCComparison
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualMultiStarEscape
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualMultiStarPulledMotion GeneralMultibrot.ActualMultiStarGraph
open GeneralMultibrot.ActualMultiStarMarks GeneralMultibrot.ActualMultiStarGeometry
open GeneralMultibrot.ActualMultiStarTransportPieces GeneralMultibrot.ActualMultiNonreturnValueBranches
open GeneralMultibrot.ActualParameterPuzzleNest GeneralMultibrot.ActualParameterTransportPieces
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualAKLSMotionAnalyticQC GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 5200000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_finite_multistar_QC_comparison_of_selected_times -/
theorem actual_finite_multistar_QC_comparison_of_selected_times {d Q N:ℕ}(hd:2≤d)(hQ:0<Q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b){R:ℝ}(hR:0<R)(n:ℕ)
    (k:Fin N→ℕ)(hk:∀i,0<k i)
    (hDis:Pairwise (Disjoint on fun i:Fin N=>multiOrbitPiece hd a Q R n (k i))):
    let A:=dividingPhases d hd a Q
    let V:=fun c:ℂ=>puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n)
    ∃H:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧
      (∀u:ℂ,‖u‖=1→∀t≥R,H (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u t)∧
      exactRayMark d hd a b (pulledPhases d n A) H∧
      (∀i:Fin N,H (criticalOrbit d a (k i))=criticalOrbit d b (k i))∧
      H '' V a=V b∧
      ∀i:Fin N,H '' connectedComponentIn (V a) (criticalOrbit d a (k i))=
        connectedComponentIn (V b) (criticalOrbit d b (k i)):=by
  intro A V
  obtain ⟨H,β,hβ,hHigh,hRay,hV,hCells⟩:=GeneralMultibrot.FullFiberSpecialized.ActualB13FiniteMultiStarComparison.actual_finite_multistar_before_point_correction hd hQ E hE ha hb hCut hR n
  change H '' V a=V b at hV
  let U:=fun i:Fin N=>connectedComponentIn (V b) (criticalOrbit d b (k i))
  let P:=fun i:Fin N=>connectedComponentIn (V a) (criticalOrbit d a (k i))
  let x:=fun i:Fin N=>H (criticalOrbit d a (k i))
  let y:=fun i:Fin N=>criticalOrbit d b (k i)
  have hU:∀i,U i=H '' P i:=fun i=>(hCells (k i) (hk i)).symm
  have hx(i:Fin N):x i∈U i:=by
    rw[hU];exact mem_image_of_mem _ (multiOrbitPiece_mem hd hQ ha hR n (k i))
  have hy(i:Fin N):y i∈U i:=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x i,hx i⟩)
  have hVo:IsOpen (V b):=by
    rw[←hV]
    exact H.isOpenMap _ (multiRegion_open_bounded hd hQ ha.1 R n).1
  have hUo(i:Fin N):IsOpen (U i):=hVo.connectedComponentIn
  have hUc(i:Fin N):IsConnected (U i):=⟨⟨x i,hx i⟩,isPreconnected_connectedComponentIn⟩
  have hUd:Pairwise (Disjoint on U):=by
    intro i j hij
    change Disjoint (U i) (U j)
    rw [hU i,hU j]
    exact disjoint_image_of_injective H.injective (hDis hij)
  obtain ⟨G,βG,hG,hGmark,hFix,hPres⟩:=actual_QC_disjoint_cell_point_correction U x y hUo hUc hUd hx hy
  let J:=hG.1.1.homeomorph G
  obtain ⟨βF,hβF⟩:=qc_comp hG hβ
  let F:=H.trans J
  have hFixOutside:∀z∉V b,G z=z:=fun z hz=>hFix z (fun he=>by obtain ⟨i,hi⟩:=mem_iUnion.1 he;exact hz (connectedComponentIn_subset _ _ hi))
  have hVG:J '' V b=V b:=actual_homeomorph_image_of_fixed_complement J _ hFixOutside
  refine ⟨F,βF,hβF,?_,?_,hGmark,?_,?_⟩
  · intro u hu t ht
    change G (H (rayPt _ a u t))=_
    rw[hHigh u hu t ht]
    apply hFixOutside
    intro hz
    have hT:=ray_green hd (globalChart d hd) hb.1 hu (hR.trans_le ht)
    have hD:1≤(d:ℝ)^n:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
    have ht':R/(d:ℝ)^n≤t:=(div_le_self hR.le hD).trans ht
    exact not_le_of_gt hz.1 (hT.symm ▸ ht')
  · intro u hu t ht
    change G (H (rayPt _ a u t))=_
    rw[hRay u hu t ht]
    apply hFixOutside
    exact fun hz=>hz.2 ⟨u,hu,Or.inl ⟨t,ht,rfl⟩⟩
  · change (J∘H) '' V a=V b
    rw [show (J∘H) '' V a=J '' (H '' V a) from (image_image J H (V a)).symm,hV,hVG]
  · intro i
    change (J∘H) '' P i=U i
    rw [show (J∘H) '' P i=J '' (H '' P i) from (image_image J H (P i)).symm,←hU i]
    exact hPres i

end GeneralMultibrot.FullFiberSpecialized.ActualB13SelectedOriginalQCComparison

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalSelectedGridCmp
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualMultiStarMarks GeneralMultibrot.ActualMultiNonreturnValueBranches
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3300000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_original_selected_full_grid_cmp -/
theorem actual_original_selected_full_grid_cmp {d N Q₀:ℕ}(hd:2≤d)(hN:0<N)(hQ₀:0<Q₀)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (T:TrackedReturn d hd a N)(C:ModelChart T)
    {ι:Type}[Finite ι](M:TrueFiniteRelativeMarks T C ι)(hι:Nonempty ι)
    {bound:ℕ}{W:ℝ}(S:Tower hd C.a bound W)(n:ℕ)
    (hModel:oldPhaseUnion hd C.a (marks d C.a S.p₀ S.q S.y S.X₀ n)⊆range M.qa)
    (hOld:range M.phase⊆eventualPhaseSet d 0 Q₀)
    {κ:Type*}[Fintype κ](u:κ→ℂ)(m q:κ→ℕ)(hq:∀i,0<q i)
    (hExtra:∀i,u i∈pulledPhases d (m i) (dividingPhases d hd a (q i)))
    {R:ℝ}(hR:0<R):
    ∃F:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic F β∧
      (∀θ:ℂ,‖θ‖=1→∀t≥R,F (rayPt (fun p=>globalChi d hd p.1 p.2) a θ t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b θ t)∧
      exactRayMark d hd a b (range M.phase) F∧exactRayMark d hd a b (range u) F∧
      ∀j∈Icc (1:ℕ) (S.p n),F (criticalOrbit d a (N*j))=criticalOrbit d b (N*j):=by
  obtain ⟨Q,D,hQ,hQdiv,hD,hExtra',hMono⟩:=actual_common_larger_rank_grid (D₀:=0) hd hQ₀ ha u m q hq hExtra
  have hPhys₀:range M.phase⊆pulledPhases d 0 (dividingPhases d hd a Q₀):=by
    intro v hv
    have h:=actual_periodic_dictionary_dividing_phases T C M hOld hv
    exact ⟨h.1.1,by simpa using h⟩
  have hPhys:range M.phase⊆pulledPhases d D (dividingPhases d hd a Q):=hPhys₀.trans hMono
  let k:Fin (S.p n)→ℕ:=fun i=>N*(i.val+1)
  have hk(i:Fin (S.p n)):0<k i:=Nat.mul_pos hN (by omega)
  have hDis:=actual_original_return_times_disjoint_from_model_tower hN hQ ha T C M hι S n D hModel hPhys hR
  obtain ⟨F,β,hF,hHigh,hRay,hMark,_,_⟩:=GeneralMultibrot.FullFiberSpecialized.ActualB13SelectedOriginalQCComparison.actual_finite_multistar_QC_comparison_of_selected_times
    hd hQ E hE ha hb hCut hR D k hk hDis
  have hU:range u⊆pulledPhases d D (dividingPhases d hd a Q):=by
    rintro v ⟨i,rfl⟩
    exact (hExtra' i).2.2
  refine ⟨F,β,hF,hHigh,fun v hv t ht=>hRay v (hPhys hv) t ht,
    fun v hv t ht=>hRay v (hU hv) t ht,?_⟩
  intro j hj
  let i:Fin (S.p n):=⟨j-1,by have:=hj.1;have:=hj.2;omega⟩
  have hi:i.val+1=j:=by dsimp[i];have:=hj.1;omega
  simpa[k,hi] using hMark i

end GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalSelectedGridCmp

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13AllOriginalStageRegistriesOneQ
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder (phaseAngle)
open GeneralMultibrot.ActualPuzzlePullbackRecurrence (pulledPhases)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.CanonicalIdeal (oldPhaseUnion)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 10000000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_all_original_stage_registries_one_Q -/
theorem actual_all_original_stage_registries_one_Q {d N Q₀ H:ℕ}(hd:2≤d)(hN:0<N)(hQ₀:0<Q₀)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (A:TrackedReturn d hd a N)(B:TrackedReturn d hd b N)
    (Ca:ModelChart A)(Cb:ModelChart B)(Ja Jb:ℂ≃ₜℂ)
    (hJa:∀z,Ja z=Ca.J z)(hJb:∀z,Jb z=Cb.J z)
    {bound:ℕ}{Ba Bb:ℝ}(Ta:Tower hd Ca.a bound Ba)(Tb:Tower hd Cb.a bound Bb)
    (hp:∀n,Ta.p n=Tb.p n)(hPM:∀j:Fin (H+1),Ta.p (j.val+1)≤Ta.p (H+1))
    (κ «λ»:Fin (H+1)→Type)(hκ:∀j,Finite (κ j))(hLambdaArg:∀j,Finite («λ» j))
    (Ma:∀j,TrueFiniteRelativeMarks A Ca (κ j))(Mb:∀j,TrueFiniteRelativeMarks B Cb («λ» j))
    (hκn:∀j,Nonempty (κ j))(hLambdaArgn:∀j,Nonempty («λ» j))
    (hPh:∀j,range (Ma j).phase=range (Mb j).phase)
    (hMa:∀j,range (Ma j).qa=⋃x∈marks d Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ (j.val+1),phases d hd Ca.a x)
    (hMb:∀j,range (Mb j).qa=⋃x∈marks d Cb.a Tb.p₀ Tb.q Tb.y Tb.X₀ (j.val+1),phases d hd Cb.a x)
    (hOld:∀j,range (Ma j).phase⊆eventualPhaseSet d 0 Q₀)
    (Band:∀j:Fin (H+1),Fin (Ta.p (j.val+1))→OriginalRawRankBand hd a A.L)
    (Mate:∀j i,OriginalRankBandMate B.L (Band j i) (Ta.p (j.val+1)))
    (Seed:Fin (H+1)→OriginalForwardRankSeed hd a A.L)(x':Fin (H+1)→ℂ)
    (hx':∀j,x' j∈littleFill B.L)(hSeed:∀j,(Seed j).A∈landingAngles d hd b (x' j)):
    let M:=Ta.p (H+1)
    ∃G:∀j,OriginalGridRegistry (Band j) (Seed j) (Ta.p (j.val+1)),
      (∀j,Finite (OriginalGridIndex (Band j) (Ta.p (j.val+1))))∧
      ∃Q:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic Q β∧
        ∃r:ℝ,0<r∧r≤1∧
        (∀u:ℂ,‖u‖=1→∀t≥r,Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
          rayPt (fun p=>globalChi d hd p.1 p.2) b u t)∧
        (∀k∈Icc (1:ℕ) M,Q (criticalOrbit d a (N*k))=criticalOrbit d b (N*k))∧
        (∀j i,Q ((G j).x i)∈littleFill B.L)∧
        (∀j i,(G j).A i∈landingAngles d hd b (Q ((G j).x i)))∧
        (∀j i,Q ((G j).x i)∉positivePostcritical d b)∧
        (∀j i,Q '' range (Band j i).R.x=range (Mate j i).R.x)∧
        (∀j (i:Fin (Ta.p (j.val+1))),Q ((G j).x (Sum.inr i))=(criticalIter d b)^[N*i.val] (x' j))∧
        (∀j i t,0<t→Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle ((G j).A i)) t)=
          rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle ((G j).A i)) t)∧
        Nonempty (∀j:Fin (H+1),OriginalTerminalAt (a:=a) (b:=b) Ta Tb Ja Jb Q j.val (hp (j.val+1)) r):=by
  classical
  intro M
  let jmax:Fin (H+1):=⟨H,Nat.lt_succ_self H⟩
  have hG(j:Fin (H+1)):=actual_complete_original_grid_registry hd hN ha A.L (Band j) (Seed j) (Ta.p (j.val+1))
  letI (j:Fin (H+1)):Finite (OriginalGridIndex (Band j) (Ta.p (j.val+1))):=(hG j).1
  let G(j:Fin (H+1)):=Classical.choice (hG j).2
  have hV(j:Fin (H+1)):=actual_original_registry_with_full_raw_cuts hd hN ha A.L (Band j) (Seed j) (G j)
  letI (j:Fin (H+1)):Finite (OriginalFullGridIndex (Band j) (Ta.p (j.val+1))):=(hV j).1
  letI (j:Fin (H+1)):Finite (κ j):=hκ j
  let V(j:Fin (H+1)):=Classical.choice (hV j).2
  let I:=Sum (Σj:Fin (H+1),OriginalFullGridIndex (Band j) (Ta.p (j.val+1))) (Σj:Fin (H+1),κ j)
  letI:Fintype I:=Fintype.ofFinite I
  let u:I→ℂ
    | .inl ⟨j,i⟩=>(V j).u i
    | .inr ⟨j,i⟩=>(Ma j).phase i
  let m:I→ℕ
    | .inl ⟨j,i⟩=>(V j).m i
    | .inr _=>0
  let q:I→ℕ
    | .inl ⟨j,i⟩=>(V j).q i
    | .inr _=>Q₀
  have hq(i:I):0<q i:=by cases i with | inl i=>exact (V i.1).hq i.2 | inr _=>exact hQ₀
  have hgrid(i:I):u i∈pulledPhases d (m i) (dividingPhases d hd a (q i)):=by
    cases i with
    | inl i=>exact (V i.1).grid i.2
    | inr i=>exact ⟨(hOld i.1 (mem_range_self i.2)).1,
        by simpa only[u,m,q,pow_zero,pow_one] using actual_periodic_dictionary_dividing_phases A Ca (Ma i.1) (hOld i.1) (mem_range_self i.2)⟩
  let J:=Σj:Fin (H+1),Fin (Ta.p (j.val+1))
  let h:J→ℝ:=fun ij=>(Band ij.1 ij.2).H/(d:ℝ)^(Band ij.1 ij.2).m
  letI:Fintype J:=Fintype.ofFinite J
  let L:=insert (1:ℝ) (Finset.univ.image h)
  have hL:L.Nonempty:=⟨1,Finset.mem_insert_self _ _⟩
  let r:=L.min' hL
  have hr:0<r:=by
    unfold r
    rcases Finset.mem_insert.1 (Finset.min'_mem L hL) with he|he
    · rw[he];norm_num
    · obtain ⟨ij,hi,e⟩:=Finset.mem_image.1 he
      rw[←e];exact div_pos (Mate ij.1 ij.2).hH (pow_pos (by exact_mod_cast (show 0<d by omega)) _)
  have hr1:r≤1:=Finset.min'_le L 1 (Finset.mem_insert_self _ _)
  have hrH(j:Fin (H+1))(i:Fin (Ta.p (j.val+1))):r≤(Band j i).H/(d:ℝ)^(Band j i).m:=
    Finset.min'_le L _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨j,i⟩,Finset.mem_univ _,rfl⟩))
  have hModel:oldPhaseUnion hd Ca.a (marks d Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ (H+1))⊆range (Ma jmax).qa:=by rw[hMa jmax];rfl
  obtain ⟨Q,β,hQ,hHigh,hOldRay,hRay,hMark⟩:=GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalSelectedGridCmp.actual_original_selected_full_grid_cmp hd hN hQ₀ E hE
    ha hb hCut A Ca (Ma jmax) (hκn jmax) Ta (H+1) hModel (hOld jmax) u m q hq hgrid hr
  have hRankRay(j:Fin (H+1)):exactRayMark d hd a b (range (V j).u) Q:=by
    rintro w ⟨i,rfl⟩
    exact hRay _ ⟨Sum.inl ⟨j,i⟩,rfl⟩
  have hStageRay(j:Fin (H+1)):exactRayMark d hd a b (range (Ma j).phase) Q:=by
    rintro w ⟨i,rfl⟩
    exact hRay _ ⟨Sum.inr ⟨j,i⟩,rfl⟩
  have hEach(j:Fin (H+1)):=actual_paired_original_complete_registry hd hN ha hb (Mate j) (hx' j)
    (hSeed j) (G j) (V j) Q (hRankRay j) hr (hrH j) hHigh
    (fun k hk=>hMark k ⟨hk.1,hk.2.trans (hPM j)⟩)
  obtain ⟨Term,_,_⟩:=actual_all_depth_terminal_paths_same_Q hd hN ha hb A B Ca Cb Ja Jb Q hJa hJb
    Ta Tb (fun j:Fin (H+1)=>j.val) (fun j=>hp (j.val+1)) hPM κ «λ» hκ hLambdaArg Ma Mb hκn hLambdaArgn hPh hMa hMb
    hMark hr hr1 hHigh hStageRay
  exact ⟨G,fun j=>(hG j).1,Q,β,hQ,r,hr,hr1,hHigh,hMark,
    fun j=>(hEach j).1,fun j=>(hEach j).2.1,fun j=>(hEach j).2.2.1,
    fun j=>(hEach j).2.2.2.1,fun j=>(hEach j).2.2.2.2.2.1,fun j=>(hEach j).2.2.2.2.2.2,⟨Term⟩⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13AllOriginalStageRegistriesOneQ

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13CanonicalDictionaryFromOneQProducer
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualALHybridCompleteMarks
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 12000000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_canonical_dictionary_from_one_Q_producer -/
theorem actual_canonical_dictionary_from_one_Q_producer
    {d N Q₀ l J:ℕ}(hd:2≤d)(hN:0<N)(hQ₀:0<Q₀)
    (Ext:ExteriorData d)(hExt:∀c,Ext.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (Bornology.cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (Bornology.cobounded ℂ) (𝓝 β))
    {Ccap:ℝ}(hCcap:1≤Ccap)(Control:FixedRankPatchControl hd a b C.Ca.a C.Cb.a Ja Jb Ccap)
    {bound:ℕ}{Ba Bb Hphys m Hg Cg Hlink C' Cx:ℝ}
    {Ta:Tower hd C.Ca.a bound Ba}{Tb:Tower hd C.Cb.a bound Bb}
    {Va:RetainedB8Tower Ta C.Ca.ha Hphys m Hg Cg}{Vb:RetainedB8Tower Tb C.Cb.ha Hphys m Hg Cg}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n))
    (TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n))
    (hp:∀n,Ta.p n=Tb.p n)(hPM:∀j:Fin (l*J+1),Ta.p (j.val+1)≤Ta.p (l*J+1))
    (hPhase:∀n,phaseAngle (Sa.seedAngle n)=phaseAngle (Sb.seedAngle n))
    (hPhA:∀n,phaseAngle (Ta.cell (n+1)).A=phaseAngle (Tb.cell (n+1)).A)
    (hPhB:∀n,phaseAngle (Ta.cell (n+1)).B=phaseAngle (Tb.cell (n+1)).B)
    (κ «λ»:Fin (l*J+1)→Type)(hκ:∀j,Finite (κ j))(hLambdaArg:∀j,Finite («λ» j))
    (Ma:∀j,TrueFiniteRelativeMarks S.base.left C.Ca (κ j))
    (Mb:∀j,TrueFiniteRelativeMarks S.base.right C.Cb («λ» j))
    (hκn:∀j,Nonempty (κ j))(hLambdaArgn:∀j,Nonempty («λ» j))
    (hPh:∀j,range (Ma j).phase=range (Mb j).phase)
    (hMa:∀j,range (Ma j).qa=⋃x∈marks d C.Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ (j.val+1),phases d hd C.Ca.a x)
    (hMb:∀j,range (Mb j).qa=⋃x∈marks d C.Cb.a Tb.p₀ Tb.q Tb.y Tb.X₀ (j.val+1),phases d hd C.Cb.a x)
    (hOld:∀j,range (Ma j).phase⊆eventualPhaseSet d 0 Q₀)
    (Band:∀j:Fin (l*J+1),Fin (Ta.p (j.val+1))→OriginalRawRankBand hd a S.base.left.L)
    (Mate:∀j i,OriginalRankBandMate S.base.right.L (Band j i) (Ta.p (j.val+1)))
    (Seed:Fin ((l*J)+1)→OriginalForwardRankSeed hd a S.base.left.L)(x':Fin ((l*J)+1)→ℂ)
    (hx':∀j,x' j∈littleFill S.base.right.L)
    (hSeed:∀j,(Seed j).A∈landingAngles d hd b (x' j))
    (hSeedA:∀j,Ja (Seed j).x=(Ta.cell (j.val+2)).y)(hSeedB:∀j,Jb (x' j)=(Tb.cell (j.val+2)).y)
    (hSeedLimA:∀j,Tendsto (fun t=>globalPhi d hd C.Ca.a (Ja
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (Seed j).A) t))) (𝓝[>]0) (𝓝 (phaseAngle (Sa.seedAngle j.val))))
    (hSeedLimB:∀j,Tendsto (fun t=>globalPhi d hd C.Cb.a (Jb
      (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (Seed j).A) t))) (𝓝[>]0) (𝓝 (phaseAngle (Sa.seedAngle j.val))))
    (FillA:Fin ((l*J)+1)→Set ℂ)
    (hMraw:∀j (i:Fin (Ta.p (j.val+1))),(Band j i).m=N*Ta.p (j.val+1)-(N*(i.val+1)-1))
    (hYraw:∀j (i:Fin (Ta.p (j.val+1))),(Band j i).y=(Band j ⟨0,Ta.p_pos _⟩).y)
    (hFraw:∀j (i:Fin (Ta.p (j.val+1))),(Band j i).F=(criticalIter d a)^[N*(i.val+1)] '' FillA j)
    (hYrawSub:∀j,range (Mate j ⟨0,Ta.p_pos _⟩).R.x⊆littleFill S.base.right.L)
    (hRawMatchA:∀j,TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J (range (Band j ⟨0,Ta.p_pos _⟩).R.x)
      (C.Ca.J '' range (Band j ⟨0,Ta.p_pos _⟩).R.x))
    (hRawMatchB:∀j,TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J (range (Mate j ⟨0,Ta.p_pos _⟩).R.x) (C.Cb.J '' range (Mate j ⟨0,Ta.p_pos _⟩).R.x))
    (hRawImageA:∀j,C.Ca.J '' range (Band j ⟨0,Ta.p_pos _⟩).R.x=range (TA j.val).census.v)
    (hRawImageB:∀j,C.Cb.J '' range (Mate j ⟨0,Ta.p_pos _⟩).R.x=range (TB j.val).census.v)
    {ARoot:ℝ}(hRa:ARoot∈landingAngles d hd C.Ca.a (Ta.cell 1).y)
    (hRb:ARoot∈landingAngles d hd C.Cb.a (Tb.cell 1).y):
    Nonempty (ActualCanonicalFiniteComparisonInput Sa Sb TA TB l J Control.δ ARoot):=by

  classical
  obtain ⟨G,hFin,Q,βQ,hQQ,r,hr,hr1,hHigh,hMark,hYFill,hYLand,hYSafe,hRawQ,hYForward,hRay,⟨Term⟩⟩:=
    GeneralMultibrot.FullFiberSpecialized.ActualB13AllOriginalStageRegistriesOneQ.actual_all_original_stage_registries_one_Q hd hN hQ₀ Ext hExt ha hb hCut
      S.base.left S.base.right C.Ca C.Cb Ja Jb hJa hJb Ta Tb hp hPM
      κ «λ» hκ hLambdaArg Ma Mb hκn hLambdaArgn hPh hMa hMb hOld Band Mate Seed x' hx' hSeed
  let Yraw (j:Fin (l*J+1)):=range (Mate j ⟨0,Ta.p_pos _⟩).R.x
  have hM:∀n≤l*J,Ta.p (n+1)≤Ta.p (l*J+1):=fun n hn=>hPM ⟨n,Nat.lt_succ_of_le hn⟩
  have hOuter:∀t≥r,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ):=by
    intro t ht θ
    exact hHigh (phaseAngle θ) (norm_phaseAngle θ) t ht
  exact actual_canonical_finite_dictionary_from_original_stage_packets hd hN ha hb C P hAligned Ja Jb Q hJa hJb
    hQA hQB hQQ hα hβ hInfA hInfB hCcap Control Sa Sb TA TB hp hM hPhase hPhA hPhB
    Term hr1 Band Seed x' hx' hSeed hSeedA hSeedB hSeedLimA hSeedLimB hFin G hYFill hYLand hYSafe hYForward
    hMark hRay hr hr1 hOuter FillA hMraw hYraw hFraw Yraw hYrawSub hRawMatchA hRawMatchB hRawImageA hRawImageB
    (fun j=>hRawQ j ⟨0,Ta.p_pos _⟩) hRa hRb

end GeneralMultibrot.FullFiberSpecialized.ActualB13CanonicalDictionaryFromOneQProducer

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13PairedCompleteOldDictionaries
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualFiniteCutRationalLamination GeneralMultibrot.ActualFiniteCutPeriodicLamination
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4300000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_paired_complete_old_dictionaries -/
theorem actual_paired_complete_old_dictionaries {d n m q:ℕ}(hd:2≤d)(hq:0<q)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (hJa:IsHomeomorph C.Ca.J)(hJb:IsHomeomorph C.Cb.J)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {X Y L M:Set ℂ}
    (hX:X⊆littleFill S.base.left.L)(hY:Y⊆littleFill S.base.right.L)
    (hA:TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J X L)
    (hB:TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J Y M)
    (hOrig:Prod.fst '' actualRayLandingPairs hd a X=Prod.fst '' actualRayLandingPairs hd b Y)
    (hEvent:Prod.fst '' actualRayLandingPairs hd a X⊆eventualPhaseSet d m q)
    (hTwo:∀u∈actualRayLandingPairs hd C.Ca.a L,∃v∈actualRayLandingPairs hd C.Ca.a L,
      u.1≠v.1∧u.2=v.2):
    let I:=actualRayLandingPairs hd C.Ca.a L
    ∃A:TrueFiniteRelativeMarks S.base.left C.Ca I,
    ∃B:TrueFiniteRelativeMarks S.base.right C.Cb I,
      A.phase=B.phase∧A.qa=B.qa∧
      (∀i,A.za i∈X∧B.za i∈Y)∧
      range A.qa=Prod.fst '' actualRayLandingPairs hd C.Ca.a L∧
      range B.qa=Prod.fst '' actualRayLandingPairs hd C.Cb.a M:=by
  classical
  intro I
  obtain ⟨A,hAX,hAqa,hAL,hAphase⟩:=actual_finite_relative_dictionary_of_global_match
    S.base.left C.Ca hX hA hTwo
  have hOrigPair(i:I):(A.phase i,A.za i)∈actualRayLandingPairs hd a X:=
    ⟨A.unit i,hAX i,A.zaLand i⟩
  have hChoose(i:I):∃z∈Y,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (A.phase i)) (𝓝[>]0) (𝓝 z):=by
    have h:A.phase i∈Prod.fst '' actualRayLandingPairs hd b Y:=
      hOrig ▸ mem_image_of_mem Prod.fst (hOrigPair i)
    obtain ⟨⟨u,z⟩,hz,he⟩:=h
    exact ⟨z,hz.2.1,he ▸ hz.2.2⟩
  choose z hz hLand using hChoose
  have hPairB(i:I):(A.phase i,z i)∈actualRayLandingPairs hd b Y:=⟨A.unit i,hz i,hLand i⟩
  have hChooseB(i:I):∃u∈actualRayLandingPairs hd C.Cb.a M,u.2=C.Cb.J (z i)∧
      Tendsto (fun t=>globalPhi d hd C.Cb.a (C.Cb.J
        (rayPt (fun p=>globalChi d hd p.1 p.2) b (A.phase i) t))) (𝓝[>]0) (𝓝 u.1):=hB.1 _ (hPairB i)
  choose u hu huEq huLim using hChooseB
  have hAligned' :∀j v,v∈physicalFullPulledPhases S.base.left j C.x→P.Hb j v=(1:ℂ)*P.Ha j v:=by
    intro j v hv;simpa using (hAligned j v hv).symm
  have hPhase(i:I):(u i).1=A.qa i:=by
    have h:=actual_any_common_physical_ray_model_rotation hd ha hb C P hJa hJb hα hβ hInf hInG hAligned'
      (A.zaK i) (hY (hz i)) (A.unit i) (A.qaUnit i) (hu i).1
      (A.zaLand i) (hLand i) (A.qaLim i) (huLim i) (A.qaLand i) (huEq i ▸ (hu i).2.2)
    simpa using h
  have hEventA(i:I):A.phase i∈eventualPhaseSet d m q:=hEvent (mem_image_of_mem Prod.fst (hOrigPair i))
  have hPair(i j:I)(h:A.za i=A.za j):z i=z j:=by
    obtain ⟨w,hw,hw'⟩:=(GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd hq (hEventA i) (hEventA j)
      ha hb hCut).1 ⟨A.za i,A.zaLand i,h.symm ▸ A.zaLand j⟩
    exact (tendsto_nhds_unique (hLand i) hw).trans (tendsto_nhds_unique hw' (hLand j))
  let B:TrueFiniteRelativeMarks S.base.right C.Cb I:=
    {phase:=A.phase
     za:=z
     qa:=A.qa
     unit:=A.unit
     qaUnit:=A.qaUnit
     phaseInj:=A.phaseInj
     qaInj:=A.qaInj
     zaK:=fun i=>hY (hz i)
     zaLand:=hLand
     qaLand:=fun i=>hPhase i ▸ (huEq i ▸ (hu i).2.2)
     qaLim:=fun i=>hPhase i ▸ huLim i
     two:=fun i=>by obtain ⟨j,hji,hj⟩:=A.two i;exact ⟨j,hji,hPair j i hj⟩}
  refine ⟨A,B,rfl,rfl,fun i=>⟨hAX i,hz i⟩,hAL,?_⟩
  apply subset_antisymm
  · rintro v ⟨i,rfl⟩
    exact ⟨u i,hu i,hPhase i⟩
  · rintro v ⟨⟨v,z'⟩,hv,rfl⟩
    obtain ⟨⟨w,y'⟩,hw,he,hWB⟩:=hB.2 (v,z') hv
    have hwOrig:w∈Prod.fst '' actualRayLandingPairs hd a X:=hOrig.symm ▸ mem_image_of_mem Prod.fst hw
    obtain ⟨⟨w',x'⟩,hw',hW⟩:=hwOrig
    have hEq:w'=w:=hW
    subst w'
    obtain ⟨⟨v',x''⟩,hv',he',hWA⟩:=hA.1 (w,x') hw'
    have hPh:=actual_any_common_physical_ray_model_rotation hd ha hb C P hJa hJb hα hβ hInf hInG hAligned'
      (hX hw'.2.1) (hY hw.2.1) hw'.1 hv'.1 hv.1 hw'.2.2 hw.2.2 hWA hWB
      (he' ▸ hv'.2.2) (he ▸ hv.2.2)
    have hPh':v=v':=by simpa using hPh
    have hMem:v'∈range A.qa:=hAL.symm ▸ mem_image_of_mem Prod.fst hv'
    rw[hPh']
    exact hMem

end GeneralMultibrot.FullFiberSpecialized.ActualB13PairedCompleteOldDictionaries

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13AccumulatedOldGlobalMatch
open Set Topology Filter Function Complex Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3000000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_paired_tower_complete_old_dictionaries -/
theorem actual_paired_tower_complete_old_dictionaries {d N:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (hJa:IsHomeomorph C.Ca.J)(hJb:IsHomeomorph C.Cb.J)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {bound:ℕ}{W W':ℝ}
    (Ta:Tower hd C.Ca.a bound W)(Tb:Tower hd C.Cb.a bound W')
    (X₀ Y₀:Set ℂ)(X Y:ℕ→Set ℂ)
    (hX₀:X₀⊆littleFill S.base.left.L)(hY₀:Y₀⊆littleFill S.base.right.L)
    (hX:∀j,X j⊆littleFill S.base.left.L)(hY:∀j,Y j⊆littleFill S.base.right.L)
    (hBaseA:TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J X₀ Ta.X₀)
    (hBaseB:TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J Y₀ Tb.X₀)
    (hStageA:∀j,TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J (X j)
      (range (fun i:Fin (Ta.p j)=>(criticalIter d C.Ca.a)^[i.val] (Ta.y j))))
    (hStageB:∀j,TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J (Y j)
      (range (fun i:Fin (Tb.p j)=>(criticalIter d C.Cb.a)^[i.val] (Tb.y j))))
    (hBase:originalPhaseSet hd a X₀=originalPhaseSet hd b Y₀)
    (hStep:∀j,originalPhaseSet hd a (X j)=originalPhaseSet hd b (Y j))
    (n q₀ Q:ℕ)(hQ:0<Q)(q:ℕ→ℕ)
    (hBaseEnv:originalPhaseSet hd a X₀⊆eventualPhaseSet d 0 q₀)(hQ₀:q₀∣Q)
    (hEnv:∀j<n,originalPhaseSet hd a (X j)⊆eventualPhaseSet d 0 (q j))
    (hDiv:∀j<n,q j∣Q):
    let L:=marks d C.Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ n
    let M:=marks d C.Cb.a Tb.p₀ Tb.q Tb.y Tb.X₀ n
    let I:=actualRayLandingPairs hd C.Ca.a L
    I.Finite∧I.Nonempty∧
    ∃A:TrueFiniteRelativeMarks S.base.left C.Ca I,
    ∃B:TrueFiniteRelativeMarks S.base.right C.Cb I,
      A.phase=B.phase∧A.qa=B.qa∧
      range A.phase⊆eventualPhaseSet d 0 Q∧
      range A.qa=⋃x∈L,phases d hd C.Ca.a x∧range B.qa=⋃y∈M,phases d hd C.Cb.a y∧
      (∀i,A.za i∈accumulatedPhysicalMarks X₀ X n∧B.za i∈accumulatedPhysicalMarks Y₀ Y n):=by
  intro L M I
  let X':=accumulatedPhysicalMarks X₀ X n
  let Y':=accumulatedPhysicalMarks Y₀ Y n
  have hXA:=actual_accumulated_physical_marks_subset X hX₀ hX n
  have hYB:=actual_accumulated_physical_marks_subset Y hY₀ hY n
  have hA':=actual_accumulated_old_global_match Ta C.Ca.J X₀ X hBaseA hStageA n
  have hB':=actual_accumulated_old_global_match Tb C.Cb.J Y₀ Y hBaseB hStageB n
  have hOrig:=actual_original_accumulated_phase_family hd X Y hBase hStep n
  have hEvent:=actual_original_accumulated_phase_envelope hd X q hBaseEnv hQ₀ hEnv hDiv
  obtain ⟨hI,hIn,hTwo,hLph⟩:=actual_tower_complete_old_ray_pairs Ta C.Ca.ha n
  obtain ⟨_,_,_,hMph⟩:=actual_tower_complete_old_ray_pairs Tb C.Cb.ha n
  obtain ⟨A,B,hPhase,hQa,hZ,hAqa,hBqa⟩:=GeneralMultibrot.FullFiberSpecialized.ActualB13PairedCompleteOldDictionaries.actual_paired_complete_old_dictionaries hd hQ ha hb hCut C P hAligned
    hJa hJb hα hβ hInf hInG hXA hYB hA' hB' hOrig hEvent hTwo
  refine ⟨hI,hIn,A,B,hPhase,hQa,?_,hAqa.trans hLph,hBqa.trans hMph,hZ⟩
  rintro u ⟨i,rfl⟩
  exact hEvent ⟨(A.phase i,A.za i),⟨A.unit i,(hZ i).1,A.zaLand i⟩,rfl⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13AccumulatedOldGlobalMatch

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13PairedTowerPhaseEnvelope
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualFiniteCutPeriodicLamination (ActualColand)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3500000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_periodic_portrait_eq_from_common_label -/
theorem actual_periodic_portrait_eq_from_common_label {d Q:ℕ}(hd:2≤d)(hQ:0<Q)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hA:actualLandedPhases d hd a x⊆eventualPhaseSet d 0 Q)
    (hB:actualLandedPhases d hd b y⊆eventualPhaseSet d 0 Q)
    {u:ℂ}(huA:u∈actualLandedPhases d hd a x)(huB:u∈actualLandedPhases d hd b y):
    actualLandedPhases d hd a x=actualLandedPhases d hd b y:=by
  apply subset_antisymm
  · intro v hv
    have hRel:ActualColand d hd a u v:=⟨x,huA.2,hv.2⟩
    obtain ⟨z,hzu,hzv⟩:=(GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd hQ (hA huA) (hA hv) ha hb hCut).1 hRel
    have he:z=y:=tendsto_nhds_unique hzu huB.2
    exact ⟨hv.1,he ▸ hzv⟩
  · intro v hv
    have hRel:ActualColand d hd b u v:=⟨y,huB.2,hv.2⟩
    obtain ⟨z,hzu,hzv⟩:=(GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd hQ (hB huB) (hB hv) ha hb hCut).2 hRel
    have he:z=x:=tendsto_nhds_unique hzu huA.2
    exact ⟨hv.1,he ▸ hzv⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13PairedTowerPhaseEnvelope

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13SingletonMatchAndPortraitFromStage
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.ActualSatellitePortraitCard (actualLandedPhases)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3000000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_anchor_portrait_from_fixed_common_phase -/
theorem actual_anchor_portrait_from_fixed_common_phase {d p Q:ℕ}(hd:2≤d)(hQ:0<Q)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    {A:ℝ}(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hFix:(phaseAngle A)^(d^Q)=phaseAngle A):
    actualLandedPhases d hd a x=actualLandedPhases d hd b y:=by
  have hAllA:actualLandedPhases d hd a x⊆eventualPhaseSet d 0 Q:=by
    intro u hu
    have hμ:cycleMultiplier d a x p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 _ _ hx.periodic)).ne')
    have hP:=periodic_anchor_forces_every_landing_phase hd ha.1 hx hμ hQ (norm_phaseAngle A) hu.1 hA hu.2 hFix
    exact ⟨hu.1,by simpa only[pow_zero,pow_one] using hP⟩
  have hAllB:actualLandedPhases d hd b y⊆eventualPhaseSet d 0 Q:=by
    intro u hu
    have hμ:cycleMultiplier d b y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hb.2.1 _ _ hy.periodic)).ne')
    have hP:=periodic_anchor_forces_every_landing_phase hd hb.1 hy hμ hQ (norm_phaseAngle A) hu.1 hB hu.2 hFix
    exact ⟨hu.1,by simpa only[pow_zero,pow_one] using hP⟩
  exact GeneralMultibrot.FullFiberSpecialized.ActualB13PairedTowerPhaseEnvelope.actual_periodic_portrait_eq_from_common_label hd hQ ha hb hCut hAllA hAllB
    ⟨norm_phaseAngle A,hA⟩ ⟨norm_phaseAngle A,hB⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13SingletonMatchAndPortraitFromStage

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13SeedBeforeQFromNextStage
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4700000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_seed_before_Q_from_next_original_first_band -/
theorem actual_seed_before_Q_from_next_original_first_band
    {d N M:ℕ}(hd:2≤d)(hN:0<N){a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {ι:Type}[Finite ι](Band:ι→OriginalRawRankBand hd a S.base.left.L)
    (Next:OriginalRawRankBand hd a S.base.left.L){M':ℕ}(Mate:OriginalRankBandMate S.base.right.L Next M')
    (ht:Mate.t=N-1)
    (hRa:∃j:Fin d,Next.R.x j=(criticalIter d a)^[N-1] Next.y)
    (hRb:∃j:Fin d,Mate.R.x j=(criticalIter d b)^[N-1] Mate.y)
    (hYPer:ExactPeriodicPoint d b Mate.y Next.p)
    {XA XB YA YB:Set ℂ}
    (hMA:TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J XA YA)
    (hMB:TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J XB YB)
    {u v:ℂ}
    (hx:(criticalIter d a)^[N-1] Next.y∈XA)
    (hy:(criticalIter d b)^[N-1] Mate.y∈XB)
    (hu:u∈YA)(hv:v∈YB)
    (hU:Ja ((criticalIter d a)^[N-1] Next.y)=u)
    (hV:Jb ((criticalIter d b)^[N-1] Mate.y)=v)
    {A:ℝ}(hA:A∈landingAngles d hd C.Ca.a u):
    ∃Seed:OriginalForwardRankSeed hd a S.base.left.L,∃x':ℂ,
      x'=(criticalIter d b)^[N-1] Mate.y∧x'∈littleFill S.base.right.L∧
      Seed.A∈landingAngles d hd b x'∧
      Ja Seed.x=u∧Jb x'=v∧
      (Tendsto (fun t=>globalPhi d hd C.Ca.a (Ja
        (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle Seed.A) t))) (𝓝[>]0) (𝓝 (phaseAngle A)))∧
      (Tendsto (fun t=>globalPhi d hd C.Cb.a (Jb
        (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle Seed.A) t))) (𝓝[>]0) (𝓝 (phaseAngle A))) :=by
  obtain ⟨Seed,hq,hxSeed,hSeedAngle,hyFill,hLandB⟩:=
    actual_forward_rank_seed_from_first_band hd hN ha hb Next Mate ht hRa hRb
  let y:ℂ:=(criticalIter d b)^[N-1] Mate.y
  have hExact:ExactPeriodicPoint d a Seed.x Next.p:=hxSeed.symm ▸ exact_periodic_shift Next.hy (N-1)
  have hExactB:ExactPeriodicPoint d b y Next.p:=exact_periodic_shift hYPer (N-1)
  have hPortrait:=GeneralMultibrot.FullFiberSpecialized.ActualB13SingletonMatchAndPortraitFromStage.actual_anchor_portrait_from_fixed_common_phase hd (Nat.mul_pos hN Seed.hq)
    ha hb hCut hExact hExactB Seed.hA hLandB Seed.hFix
  have hJu:Ja Seed.x=u:=hxSeed ▸ hU
  have hSv:Seed.x∈XA:=hxSeed ▸ hx
  have hJiA:InjOn C.Ca.J XA:=fun z _ w _ he=>Ja.injective (by rwa[hJa,hJa])
  have hJiB:InjOn C.Cb.J XB:=fun z _ w _ he=>Jb.injective (by rwa[hJb,hJb])
  have hSingA:=actual_singleton_global_match_of_actual_member hd hJiA hSv hu
    ((hJa _).symm.trans hJu) hMA
  have hSingB:=actual_singleton_global_match_of_actual_member hd hJiB hy hv
    ((hJb _).symm.trans hV) hMB
  obtain ⟨Seed',_,hX,hL,hLimA,hLimB,_⟩:=
    actual_fixed_paired_seed_and_complete_grid_before_Q (M:=M) hd hN ha hb C P hAligned Ja Jb hJa hJb
      hα hβ hInfA hInfB Band Seed hExact hyFill hJu hV hSingA hSingB hPortrait hA
  exact ⟨Seed',y,rfl,hyFill,hL,hX ▸ hJu,hV,hLimA,hLimB⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13SeedBeforeQFromNextStage

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13CanonicalDictionaryFromShiftedOriginPackets
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualGRLocalReturnShrink (MarkedReturnData)
open GeneralMultibrot.ActualGRModelStageRealization (markedReturn_cast_fill_eq)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.CanonicalFullContinuum (actualRayLandingPairs)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 15000000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_canonical_dictionary_from_shifted_origin_packets -/
theorem actual_canonical_dictionary_from_shifted_origin_packets
    {d N l J:ℕ}(hd:2≤d)(hN:0<N)
    (Ext:ExteriorData d)(hExt:∀c,Ext.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (Bornology.cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (Bornology.cobounded ℂ) (𝓝 β))
    {Ccap:ℝ}(hCcap:1≤Ccap)(Control:FixedRankPatchControl hd a b C.Ca.a C.Cb.a Ja Jb Ccap)
    {bound:ℕ}{Ba Bb Hphys m Hg Cg Hlink C' Cx:ℝ}
    {Ta:Tower hd C.Ca.a bound Ba}{Tb:Tower hd C.Cb.a bound Bb}
    {Va:RetainedB8Tower Ta C.Ca.ha Hphys m Hg Cg}{Vb:RetainedB8Tower Tb C.Cb.ha Hphys m Hg Cg}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n))
    (TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n))
    (hp:∀n,Ta.p n=Tb.p n)
    (O:∀j,ActualShiftedOriginStageData (E:=Ext) S.base.left S.base.right C.Ca C.Cb Ta Tb hp j)
    (D:∀j,ActualShiftedOriginPacket (O j))
    (hX0A:Ta.X₀={(Ta.cell 0).y})(hX0B:Tb.X₀={(Tb.cell 0).y})
    (hYA:∀n,Ta.y n=(Ta.cell (n+1)).y)(hYB:∀n,Tb.y n=(Tb.cell (n+1)).y)
    (hPhase:∀n,phaseAngle (Sa.seedAngle n)=phaseAngle (Sb.seedAngle n))
    (hPhA:∀n,phaseAngle (Ta.cell (n+1)).A=phaseAngle (Tb.cell (n+1)).A)
    (hPhB:∀n,phaseAngle (Ta.cell (n+1)).B=phaseAngle (Tb.cell (n+1)).B)
    {ARoot:ℝ}(hRa:ARoot∈landingAngles d hd C.Ca.a (Ta.cell 1).y)
    (hRb:ARoot∈landingAngles d hd C.Cb.a (Tb.cell 1).y):
    Nonempty (ActualCanonicalFiniteComparisonInput Sa Sb TA TB l J Control.δ ARoot):=by
  classical
  let H:=l*J
  let Q₀:=N*Ta.p (H+1)
  have hQ₀:0<Q₀:=Nat.mul_pos hN (Ta.p_pos _)
  have hDvd(n m:ℕ)(hn:n≤m):Ta.p n∣Ta.p m:=by
    induction m,hn using Nat.le_induction with
    | base=>exact dvd_rfl
    | succ m hm ih=>exact ih.trans ⟨Ta.q m,rfl⟩
  have hPM(j:Fin (H+1)):Ta.p (j.val+1)≤Ta.p (H+1):=
    Nat.le_of_dvd (Ta.p_pos _) (hDvd _ _ (by omega))
  have hEnv(j:ℕ)(hj:j≤H+1):originalPhaseSet hd a (D j).X⊆eventualPhaseSet d 0 Q₀:=by
    have h:((N*actualOriginP Ta j)*actualOriginQ Ta j)=N*Ta.p j:=by
      rw[Nat.mul_assoc,actual_origin_period_product]
    have e:= (D j).envelope
    rw[h] at e
    exact e.trans (actual_periodic_original_phase_envelope_mono (Nat.mul_dvd_mul_left N (hDvd _ _ hj)))
  have hSingletonA:range (fun i:Fin (actualOriginP Ta 0)=>(criticalIter d C.Ca.a)^[i.val] (Ta.cell 0).y)=Ta.X₀:=by
    refine Eq.trans ?_ hX0A.symm
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      have hi:i.val=0:=by have h:=i.isLt;change i.val<1 at h;omega
      simp[hi]
    · intro hz;rw[mem_singleton_iff.1 hz];exact ⟨⟨0,by simp[actualOriginP]⟩,by simp⟩
  have hSingletonB:range (fun i:Fin (actualOriginP Ta 0)=>(criticalIter d C.Cb.a)^[i.val] (Tb.cell 0).y)=Tb.X₀:=by
    refine Eq.trans ?_ hX0B.symm
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      have hi:i.val=0:=by have h:=i.isLt;change i.val<1 at h;omega
      simp[hi]
    · intro hz;rw[mem_singleton_iff.1 hz];exact ⟨⟨0,by simp[actualOriginP]⟩,by simp⟩
  have hBaseA:= (D 0).matchA
  have hBaseB:= (D 0).matchB
  rw[hSingletonA] at hBaseA
  rw[hSingletonB] at hBaseB
  have hStageA(j:ℕ):TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J (D (j+1)).X
      (range (fun i:Fin (Ta.p j)=>(criticalIter d C.Ca.a)^[i.val] (Ta.y j))):=by
    rw[hYA];exact (D (j+1)).matchA
  have hStageB(j:ℕ):TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J (D (j+1)).Y
      (range (fun i:Fin (Tb.p j)=>(criticalIter d C.Cb.a)^[i.val] (Tb.y j))):=by
    rw[hYB,←hp j];exact (D (j+1)).matchB
  have hDict(j:Fin (H+1)):=GeneralMultibrot.FullFiberSpecialized.ActualB13AccumulatedOldGlobalMatch.actual_paired_tower_complete_old_dictionaries hd ha hb hCut C P hAligned
    (by simpa only[←funext hJa] using Ja.isHomeomorph) (by simpa only[←funext hJb] using Jb.isHomeomorph)
    hα hβ (by simpa only[hJa] using hInfA) (by simpa only[hJb] using hInfB)
    Ta Tb (D 0).X (D 0).Y (fun n=>(D (n+1)).X) (fun n=>(D (n+1)).Y)
    (D 0).Xsub (D 0).Ysub (fun n=>(D (n+1)).Xsub) (fun n=>(D (n+1)).Ysub)
    hBaseA hBaseB hStageA hStageB (D 0).phase (fun n=>(D (n+1)).phase)
    (j.val+1) Q₀ Q₀ hQ₀ (fun _=>Q₀) (hEnv 0 (by omega)) dvd_rfl
    (fun n hn=>hEnv (n+1) (by omega)) (fun _ _=>dvd_rfl)
  let I(j:Fin (H+1)):=actualRayLandingPairs hd C.Ca.a (marks d C.Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ (j.val+1))
  choose Ma Mb hPhase' hQa hOld hMa hMb hZA using fun j=> (hDict j).2.2
  have hFin(j:Fin (H+1)):Finite (I j):=(hDict j).1.to_subtype
  have hNon(j:Fin (H+1)):Nonempty (I j):=(hDict j).2.1.to_subtype
  let Band(j:Fin (H+1)):= (D (j.val+1)).Band
  let Mate(j:Fin (H+1)):= (D (j.val+1)).Mate
  have hBaseFiberA(j:Fin (H+1)):
      TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J (range (Band j ⟨0,Ta.p_pos _⟩).R.x)
        (C.Ca.J ''range (Band j ⟨0,Ta.p_pos _⟩).R.x)∧
      C.Ca.J ''range (Band j ⟨0,Ta.p_pos _⟩).R.x=range (TA j.val).census.v:=by
    let n:=j.val+1
    let B:=Band j ⟨0,Ta.p_pos _⟩
    let O' :=O n
    let D' :=D n
    let e:=actual_origin_period_product Ta n
    let U:MarkedReturnData d (N*Ta.p n) a:=congrArg (fun z:ℕ=>N*z) e ▸ markedReturnOfTracked O'.newA
    have hU:littleFill U.L=littleFill O'.newA.L:=
      markedReturn_cast_fill_eq (congrArg (fun z:ℕ=>N*z) e) (markedReturnOfTracked O'.newA)
    have hM:=D'.meta ⟨0,Ta.p_pos _⟩
    have hx:(criticalIter d a)^[N*(0+1)-1] B.y∈D'.X:=by rw[hM.2.2.1,D'.Xeq];exact ⟨⟨0,by have:=Ta.p_pos j.val;simpa[actualOriginP]⟩,rfl⟩
    have hAnchor:C.Ca.J ((criticalIter d a)^[N*(0+1)-1] B.y)=(criticalIter d C.Ca.a)^[0] (Ta.cell n).y:=by
      rw[hM.2.2.1];exact D'.anchorA ⟨0,by have:=Ta.p_pos j.val;simpa[actualOriginP]⟩
    have hPer:(criticalIter d a)^[N*Ta.p n] B.y=B.y:=by
      rw[hM.2.2.1,←e,←Nat.mul_assoc]
      exact (show IsPeriodicPt (criticalIter d a) (N*actualOriginP Ta n) O'.phys.x from O'.phys.xExact.periodic.2).mul_const (actualOriginQ Ta n)
    exact actual_base_fiber_from_literal_original_band hd hN (Ta.p_pos n) ha S.base.left C.Ca U
      (by rw[hU];exact O'.newSubA.trans O'.oldSubA) B hM.1 hM.2.1
      (by rw[hU];exact hM.2.2.2.2.2.2.2.2.2.1) hPer
      (by rw[hU,hM.2.2.1];exact D'.xIn) D'.Xsub D'.matchA hx
      (by rw[hAnchor];exact ⟨⟨0,Ta.p_pos j.val⟩,rfl⟩)
      (Ta.L n) (Ta.G n) (by rw[hU];exact O'.mapFillA) hAnchor (TA j.val).census
  have hBaseFiberB(j:Fin (H+1)):
      TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J (range (Mate j ⟨0,Ta.p_pos _⟩).R.x)
        (C.Cb.J ''range (Mate j ⟨0,Ta.p_pos _⟩).R.x)∧
      C.Cb.J ''range (Mate j ⟨0,Ta.p_pos _⟩).R.x=range (TB j.val).census.v:=by
    let n:=j.val+1
    let B:=Band j ⟨0,Ta.p_pos _⟩
    let M:=Mate j ⟨0,Ta.p_pos _⟩
    let O' :=O n
    let D' :=D n
    let e:actualOriginP Ta n*actualOriginQ Ta n=Tb.p n:=(actual_origin_period_product Ta n).trans (hp n)
    let U:MarkedReturnData d (N*Tb.p n) b:=congrArg (fun z:ℕ=>N*z) e ▸ markedReturnOfTracked O'.newB
    have hU:littleFill U.L=littleFill O'.newB.L:=
      markedReturn_cast_fill_eq (congrArg (fun z:ℕ=>N*z) e) (markedReturnOfTracked O'.newB)
    have hM:=D'.meta ⟨0,Ta.p_pos _⟩
    have hBy:M.y=D'.y:=hM.2.2.2.2.2.2.1
    have hBp:B.p=N*actualOriginP Ta n:=B.hy.2.symm.trans (hM.2.2.1.symm ▸ O'.phys.xExact.2)
    have hyPer:ExactPeriodicPoint d b M.y B.p:=hBy.symm ▸ hBp.symm ▸ D'.yPer
    have hx:(criticalIter d b)^[N*(0+1)-1] M.y∈D'.Y:=by rw[hBy,D'.Yeq];exact ⟨⟨0,by have:=Ta.p_pos j.val;simpa[actualOriginP]⟩,rfl⟩
    have hAnchor:C.Cb.J ((criticalIter d b)^[N*(0+1)-1] M.y)=(criticalIter d C.Cb.a)^[0] (Tb.cell n).y:=by
      rw[hBy];exact D'.anchorB ⟨0,by have:=Ta.p_pos j.val;simpa[actualOriginP]⟩
    have hPer:(criticalIter d b)^[N*Tb.p n] M.y=M.y:=by
      rw[hBy,←e,←Nat.mul_assoc]
      exact (show IsPeriodicPt (criticalIter d b) (N*actualOriginP Ta n) D'.y from D'.yPer.periodic.2).mul_const (actualOriginQ Ta n)
    exact actual_base_fiber_from_literal_original_mate hd hN (Tb.p_pos n) hb S.base.right C.Cb U
      (by rw[hU];exact O'.newSubB.trans O'.oldSubB) B M (hM.1.trans (hp n)) (by rw[←hp n];exact hM.2.1)
      (by rw[hU];exact hM.2.2.2.2.2.2.2.2.2.2.1) hyPer hPer
      (by rw[hU,hBy];exact D'.yIn) D'.Ysub D'.matchB hx
      (by rw[hAnchor];exact ⟨⟨0,Ta.p_pos j.val⟩,rfl⟩)
      (Tb.L n) (Tb.G n) (by rw[hU];exact O'.mapFillB) hAnchor (TB j.val).census
  have hSeed(j:Fin (H+1)):
      ∃Seed:OriginalForwardRankSeed hd a S.base.left.L,∃y:ℂ,
        y∈littleFill S.base.right.L∧Seed.A∈landingAngles d hd b y∧
        Ja Seed.x=(Ta.cell (j.val+2)).y∧Jb y=(Tb.cell (j.val+2)).y∧
        (Tendsto (fun t=>globalPhi d hd C.Ca.a (Ja (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle Seed.A) t))) (𝓝[>]0) (𝓝 (phaseAngle (Sa.seedAngle j.val))))∧
        Tendsto (fun t=>globalPhi d hd C.Cb.a (Jb (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle Seed.A) t))) (𝓝[>]0) (𝓝 (phaseAngle (Sa.seedAngle j.val))):=by
    let n:=j.val+2
    let O':=O n
    let D':=D n
    let B:=D'.Band ⟨0,Ta.p_pos _⟩
    let M:=D'.Mate ⟨0,Ta.p_pos _⟩
    have hM:=D'.meta ⟨0,Ta.p_pos _⟩
    have hBy:M.y=D'.y:=hM.2.2.2.2.2.2.1
    have hBp:B.p=N*actualOriginP Ta n:=B.hy.2.symm.trans (hM.2.2.1.symm ▸ O'.phys.xExact.2)
    have hyPer:ExactPeriodicPoint d b M.y B.p:=hBy.symm ▸ hBp.symm ▸ D'.yPer
    let i:Fin (actualOriginP Ta n):=⟨0,by dsimp[n,actualOriginP];exact Ta.p_pos _⟩
    have hXa:(criticalIter d a)^[N-1] B.y∈D'.X:=by
      rw[hM.2.2.1,D'.Xeq]
      exact ⟨i,by simp[i]⟩
    have hYb:(criticalIter d b)^[N-1] M.y∈D'.Y:=by
      rw[hBy,D'.Yeq]
      exact ⟨i,by simp[i]⟩
    have hU:Ja ((criticalIter d a)^[N-1] B.y)=(Ta.cell n).y:=by
      rw[hJa,hM.2.2.1];simpa[i] using D'.anchorA i
    have hV:Jb ((criticalIter d b)^[N-1] M.y)=(Tb.cell n).y:=by
      rw[hJb,hBy];simpa[i] using D'.anchorB i
    obtain ⟨Seed,y,_,hy,hLand,hA,hB,hLimA,hLimB⟩:=
      GeneralMultibrot.FullFiberSpecialized.ActualB13SeedBeforeQFromNextStage.actual_seed_before_Q_from_next_original_first_band (M:=Ta.p (j.val+1)) hd hN ha hb hCut C P hAligned Ja Jb
        hJa hJb hα hβ hInfA hInfB (Band j) B M (by simpa using hM.2.2.2.2.2.2.2.1)
        (by
          obtain ⟨u,hu⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.1
          have hu' : B.R.x u = (criticalIter d a)^[N-1] (O n).phys.x := by simpa using! hu
          exact ⟨u, hu'.trans (congrArg ((criticalIter d a)^[N-1]) hM.2.2.1.symm)⟩)
        (by
          obtain ⟨u,hu⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.2
          have hu' : M.R.x u = (criticalIter d b)^[N-1] D'.y := by simpa using! hu
          exact ⟨u, hu'.trans (congrArg ((criticalIter d b)^[N-1]) hBy.symm)⟩) hyPer
        D'.matchA D'.matchB hXa hYb (mem_range_self i) (mem_range_self i) hU hV (Sa.seedLand j.val)
    exact ⟨Seed,y,hy,hLand,hA,hB,hLimA,hLimB⟩
  choose Seed x' hx' hSeedL hSeedA hSeedB hSeedLimA hSeedLimB using hSeed
  exact GeneralMultibrot.FullFiberSpecialized.ActualB13CanonicalDictionaryFromOneQProducer.actual_canonical_dictionary_from_one_Q_producer hd hN hQ₀ Ext hExt ha hb C P hCut hAligned
    Ja Jb hJa hJb hQA hQB hα hβ hInfA hInfB hCcap Control Sa Sb TA TB hp hPM hPhase hPhA hPhB
    (fun j=>↥(I j)) (fun j=>↥(I j)) hFin hFin Ma Mb hNon hNon (fun j=>congrArg range (hPhase' j)) hMa hMb hOld
    Band Mate Seed x' hx' hSeedL hSeedA hSeedB hSeedLimA hSeedLimB
    (fun j=>littleFill (O (j.val+1)).newA.L)
    (fun j i=>((D (j.val+1)).meta i).2.1)
    (fun j i=>((D (j.val+1)).meta i).2.2.1.trans ((D (j.val+1)).meta ⟨0,Ta.p_pos _⟩).2.2.1.symm)
    (fun j i=>((D (j.val+1)).meta i).2.2.2.2.2.2.2.2.2.1)
    (fun j=>(Mate j ⟨0,Ta.p_pos _⟩).hSub)
    (fun j=>(hBaseFiberA j).1) (fun j=>(hBaseFiberB j).1)
    (fun j=>(hBaseFiberA j).2) (fun j=>(hBaseFiberB j).2) hRa hRb

end GeneralMultibrot.FullFiberSpecialized.ActualB13CanonicalDictionaryFromShiftedOriginPackets

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalCompletePhaseMatch
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualFiniteCutRationalLamination GeneralMultibrot.ActualFiniteCutPeriodicLamination
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2800000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_original_complete_paired_vertex_phases -/
theorem actual_original_complete_paired_vertex_phases {d m n:ℕ}(hd:2≤d)(hn:0<n)
    {a b x y u₀:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (h₀:u₀∈eventualPhaseSet d m n)
    (hA:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u₀) (𝓝[>]0) (𝓝 x))
    (hB:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u₀) (𝓝[>]0) (𝓝 y))
    (hAllA:∀u:ℂ,‖u‖=1→Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 x)→
      u∈eventualPhaseSet d m n)
    (hAllB:∀u:ℂ,‖u‖=1→Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>]0) (𝓝 y)→
      u∈eventualPhaseSet d m n):
    {u:ℂ|‖u‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 x)}=
    {u:ℂ|‖u‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>]0) (𝓝 y)}:=by
  ext u
  constructor
  · rintro ⟨hu,hU⟩
    obtain ⟨z,hz,hz'⟩:=(GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd hn
      (hAllA u hu hU) h₀ ha hb hCut).1 ⟨x,hU,hA⟩
    exact ⟨hu,(tendsto_nhds_unique hz' hB) ▸ hz⟩
  · rintro ⟨hu,hU⟩
    obtain ⟨z,hz,hz'⟩:=(GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd hn
      (hAllB u hu hU) h₀ ha hb hCut).2 ⟨y,hU,hB⟩
    exact ⟨hu,(tendsto_nhds_unique hz' hA) ▸ hz⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalCompletePhaseMatch

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalCompletePhaseMatch
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualFiniteCutRationalLamination GeneralMultibrot.ActualFiniteCutPeriodicLamination
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2800000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_original_complete_paired_ray_family -/
theorem actual_original_complete_paired_ray_family {d m n:ℕ}(hd:2≤d)(hn:0<n)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {ι:Type*}(x y u:ι→ℂ)
    (hU:∀i,u i∈eventualPhaseSet d m n)
    (hA:∀i,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (u i)) (𝓝[>]0) (𝓝 (x i)))
    (hB:∀i,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (u i)) (𝓝[>]0) (𝓝 (y i)))
    (hAllA:∀i v,‖v‖=1→Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>]0) (𝓝 (x i))→
      v∈eventualPhaseSet d m n)
    (hAllB:∀i v,‖v‖=1→Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b v) (𝓝[>]0) (𝓝 (y i))→
      v∈eventualPhaseSet d m n):
    Prod.fst '' actualRayLandingPairs hd a (range x)=
      Prod.fst '' actualRayLandingPairs hd b (range y)∧
      (∀i j,x i=x j↔y i=y j):=by
  have hEq(i:ι):=GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalCompletePhaseMatch.actual_original_complete_paired_vertex_phases hd hn ha hb hCut
    (hU i) (hA i) (hB i) (hAllA i) (hAllB i)
  constructor
  · ext v
    constructor
    · rintro ⟨⟨w,z⟩,⟨hw,⟨i,rfl⟩,hL⟩,rfl⟩
      have h: w∈{v:ℂ|‖v‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>]0) (𝓝 (x i))}:=⟨hw,hL⟩
      obtain ⟨hv,hV⟩:=hEq i ▸ h
      exact ⟨(w,y i),⟨hv,mem_range_self i,hV⟩,rfl⟩
    · rintro ⟨⟨w,z⟩,⟨hw,⟨i,rfl⟩,hL⟩,rfl⟩
      have h: w∈{v:ℂ|‖v‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b v) (𝓝[>]0) (𝓝 (y i))}:=⟨hw,hL⟩
      obtain ⟨hv,hV⟩:=(hEq i).symm ▸ h
      exact ⟨(w,x i),⟨hv,mem_range_self i,hV⟩,rfl⟩
  · intro i j
    constructor
    · intro he
      obtain ⟨z,hz,hz'⟩:=(GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd hn
        (hU i) (hU j) ha hb hCut).1 ⟨x i,hA i,he.symm ▸ hA j⟩
      exact (tendsto_nhds_unique (hB i) hz).trans (tendsto_nhds_unique hz' (hB j))
    · intro he
      obtain ⟨z,hz,hz'⟩:=(GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd hn
        (hU i) (hU j) ha hb hCut).2 ⟨y i,hB i,he.symm ▸ hB j⟩
      exact (tendsto_nhds_unique (hA i) hz).trans (tendsto_nhds_unique hz' (hA j))

end GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalCompletePhaseMatch

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRelativeOrbitPhaseFamily
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2400000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_original_paired_relative_orbit_phase_family -/
theorem actual_original_paired_relative_orbit_phase_family {d p Q:ℕ}(hd:2≤d)(hQ:0<Q)
    {a b x y u:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (hu:‖u‖=1)(hFix:u^(d^Q)=u)
    (hA:Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) a u) (𝓝[>]0) (𝓝 x))
    (hB:Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) b u) (𝓝[>]0) (𝓝 y))
    {ι:Type*}(t:ι→ℕ):
    let X:=range (fun i=>(criticalIter d a)^[t i] x)
    let Y:=range (fun i=>(criticalIter d b)^[t i] y)
    Prod.fst '' actualRayLandingPairs hd a X=Prod.fst '' actualRayLandingPairs hd b Y∧
      Prod.fst '' actualRayLandingPairs hd a X⊆eventualPhaseSet d 0 Q∧
      Prod.fst '' actualRayLandingPairs hd b Y⊆eventualPhaseSet d 0 Q∧
      ∀i j,(criticalIter d a)^[t i] x=(criticalIter d a)^[t j] x↔
        (criticalIter d b)^[t i] y=(criticalIter d b)^[t j] y:=by
  intro X Y
  let u':ι→ℂ:=fun i=>u^(d^(t i))
  let x':ι→ℂ:=fun i=>(criticalIter d a)^[t i] x
  let y':ι→ℂ:=fun i=>(criticalIter d b)^[t i] y
  have huN(i:ι):‖u' i‖=1:=by simp[u',hu]
  have huP(i:ι):(u' i)^(d^Q)=u' i:=by
    dsimp[u']
    rw[←pow_mul,Nat.mul_comm,pow_mul,hFix]
  have huE(i:ι):u' i∈eventualPhaseSet d 0 Q:=⟨huN i,by simpa only[pow_zero,pow_one] using huP i⟩
  have hLA(i:ι):Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) a (u' i)) (𝓝[>]0) (𝓝 (x' i)):=
    image_ray_lands hd (globalChart d hd) ha.1 hu (t i) hA
  have hLB(i:ι):Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) b (u' i)) (𝓝[>]0) (𝓝 (y' i)):=
    image_ray_lands hd (globalChart d hd) hb.1 hu (t i) hB
  have hAllA(i:ι)(v:ℂ)(hv:‖v‖=1)
      (hL:Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) a v) (𝓝[>]0) (𝓝 (x' i))):
      v∈eventualPhaseSet d 0 Q:=by
    have hP:ExactPeriodicPoint d a (x' i) p:=exact_periodic_shift hx (t i)
    have hμ:cycleMultiplier d a (x' i) p≠0:=
      norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 _ _ hP.periodic)).ne')
    have hpv:=periodic_anchor_forces_every_landing_phase hd ha.1 hP hμ hQ (huN i) hv (hLA i) hL (huP i)
    exact ⟨hv,by simpa only[pow_zero,pow_one] using hpv⟩
  have hAllB(i:ι)(v:ℂ)(hv:‖v‖=1)
      (hL:Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) b v) (𝓝[>]0) (𝓝 (y' i))):
      v∈eventualPhaseSet d 0 Q:=by
    have hP:ExactPeriodicPoint d b (y' i) p:=exact_periodic_shift hy (t i)
    have hμ:cycleMultiplier d b (y' i) p≠0:=
      norm_ne_zero_iff.1 ((zero_lt_one.trans (hb.2.1 _ _ hP.periodic)).ne')
    have hpv:=periodic_anchor_forces_every_landing_phase hd hb.1 hP hμ hQ (huN i) hv (hLB i) hL (huP i)
    exact ⟨hv,by simpa only[pow_zero,pow_one] using hpv⟩
  obtain ⟨hEq,hVert⟩:=GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalCompletePhaseMatch.actual_original_complete_paired_ray_family hd hQ ha hb hCut x' y' u'
    huE hLA hLB hAllA hAllB
  refine ⟨hEq,?_,?_,hVert⟩
  · rintro v ⟨⟨w,z⟩,⟨hw,⟨i,rfl⟩,hL⟩,rfl⟩
    exact hAllA i w hw hL
  · rintro v ⟨⟨w,z⟩,⟨hw,⟨i,rfl⟩,hL⟩,rfl⟩
    exact hAllB i w hw hL

end GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRelativeOrbitPhaseFamily

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRelativeStageResidues
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 1900000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_original_paired_relative_stage_phase_family -/
theorem actual_original_paired_relative_stage_phase_family {d N p q:ℕ}(hd:2≤d)
    (hN:0<N)(hp:0<p)(hq:0<q)
    {a b x y u:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hx:ExactPeriodicPoint d a x (N*p))(hy:ExactPeriodicPoint d b y (N*p))
    (hu:‖u‖=1)(hFix:u^(d^((N*p)*q))=u)
    (hA:Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) a u) (𝓝[>]0) (𝓝 x))
    (hB:Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) b u) (𝓝[>]0) (𝓝 y)):
    let X:=range (fun i:Fin p=>(criticalIter d a)^[N*(i.val+1)] ((criticalIter d a)^[N*p-1] x))
    let Y:=range (fun i:Fin p=>(criticalIter d b)^[N*(i.val+1)] ((criticalIter d b)^[N*p-1] y))
    Prod.fst '' actualRayLandingPairs hd a X=Prod.fst '' actualRayLandingPairs hd b Y∧
    Prod.fst '' actualRayLandingPairs hd a X⊆eventualPhaseSet d 0 ((N*p)*q)∧
    Prod.fst '' actualRayLandingPairs hd b Y⊆eventualPhaseSet d 0 ((N*p)*q):=by
  intro X Y
  have hX:X=range (fun i:Fin p=>(criticalIter d a)^[N*(i.val+1)-1] x):=by
    dsimp[X];congr 1;funext i;exact actual_original_relative_value_residue hN hp hx.periodic.2 i.val
  have hY:Y=range (fun i:Fin p=>(criticalIter d b)^[N*(i.val+1)-1] y):=by
    dsimp[Y];congr 1;funext i;exact actual_original_relative_value_residue hN hp hy.periodic.2 i.val
  obtain ⟨hEq,hEnvA,hEnvB,_⟩:=GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRelativeOrbitPhaseFamily.actual_original_paired_relative_orbit_phase_family hd (Nat.mul_pos (Nat.mul_pos hN hp) hq)
    ha hb hCut hx hy hu hFix hA hB (fun i:Fin p=>N*(i.val+1)-1)
  rw[hX,hY]
  exact ⟨hEq,hEnvA,hEnvB⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRelativeStageResidues

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13PairedRelativeStageOldMarkPacket
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ActualGRStageSemicontinuity (stageZeroSurvivor)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3400000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_paired_relative_stage_old_mark_packet -/
theorem actual_paired_relative_stage_old_mark_packet {d N p q:ℕ}(hd:2≤d)
    (hN:0<N)(hp:0<p)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (A:TrackedReturn d hd a N)(B:TrackedReturn d hd b N)
    (Ca:ModelChart A)(Cb:ModelChart B)(Ja Jb:ℂ≃ₜℂ)
    (hJa:∀z,Ja z=Ca.J z)(hJb:∀z,Jb z=Cb.J z)
    (Oa:TrackedReturn d hd a (N*p))(Ob:TrackedReturn d hd b (N*p))
    (Cha:TrackedReturn d hd a (N*(p*q)))(Chb:TrackedReturn d hd b (N*(p*q)))
    (hOa:littleFill Oa.L⊆littleFill A.L)(hOb:littleFill Ob.L⊆littleFill B.L)
    (hCha:littleFill Cha.L⊆littleFill Oa.L)(hChb:littleFill Chb.L⊆littleFill Ob.L)
    (hx:ExactPeriodicPoint d a x (N*p))(hy:ExactPeriodicPoint d b y (N*p))
    (hxK:x∈criticalIter d a '' littleFill Cha.L)(hyK:y∈criticalIter d b '' littleFill Chb.L)
    {U V:ℝ}(hUA:U∈landingAngles d hd a x)(hVA:V∈landingAngles d hd a x)
    (hUB:U∈landingAngles d hd b y)(hVB:V∈landingAngles d hd b y)
    (hNe:phaseAngle U≠phaseAngle V)(hPer:(phaseAngle U)^(d^((N*p)*q))=phaseAngle U)
    (hMin:∀k:ℕ,0<k→(phaseAngle U)^(d^k)=phaseAngle U→(N*p)*q≤k)
    (Sa:Stage hd E Ca.a p q)(Sb:Stage hd E Cb.a p q)
    (La:LittleReturn d Ca.a (p*q))(Lb:LittleReturn d Cb.a (p*q))
    (hFa:littleFill La=stageZeroSurvivor Sa Ca.a)(hFb:littleFill Lb=stageZeroSurvivor Sb Cb.a)
    (hIa:Ca.J '' littleFill Cha.L=littleFill La)(hIb:Cb.J '' littleFill Chb.L=littleFill Lb)
    {Ha Hb:ℝ}{Xa Xb:Set ℂ}(Ga:CellSystem hd Ca.a Ha La Xa)(Gb:CellSystem hd Cb.a Hb Lb Xb):
    let fa:=criticalIter d a
    let fb:=criticalIter d b
    let ga:=criticalIter d Ca.a
    let gb:=criticalIter d Cb.a
    let Va:=range (fun i:Fin p=>fa^[N*(i.val+1)] (fa^[N*p-1] x))
    let Vb:=range (fun i:Fin p=>fb^[N*(i.val+1)] (fb^[N*p-1] y))
    let Ma:=range (fun i:Fin p=>ga^[i.val] Ga.y)
    let Mb:=range (fun i:Fin p=>gb^[i.val] Gb.y)
    Va⊆littleFill A.L∧Vb⊆littleFill B.L∧
    Ca.J '' Va=Ma∧Cb.J '' Vb=Mb∧
    TrueGlobalMarkMatch hd a Ca.a Ca.J Va Ma∧TrueGlobalMarkMatch hd b Cb.a Cb.J Vb Mb∧
    Prod.fst '' actualRayLandingPairs hd a Va=Prod.fst '' actualRayLandingPairs hd b Vb∧
    Prod.fst '' actualRayLandingPairs hd a Va⊆eventualPhaseSet d 0 ((N*p)*q)∧
    Prod.fst '' actualRayLandingPairs hd b Vb⊆eventualPhaseSet d 0 ((N*p)*q)∧
    (∀i:Fin p,Ca.J (fa^[N*(i.val+1)-1] x)=ga^[i.val] Ga.y)∧
    ∀i:Fin p,Cb.J (fb^[N*(i.val+1)-1] y)=gb^[i.val] Gb.y:=by
  intro fa fb ga gb Va Vb Ma Mb
  obtain ⟨hVa,hMa,hMatchA,hRa⟩:=actual_relative_stage_exact_model_old_marks hd hN hp hq E hE ha
    A Ca Ja hJa Oa Cha hOa hCha hx hxK hUA hVA hNe hPer hMin Sa La hFa hIa Ga
  obtain ⟨hVb,hMb,hMatchB,hRb⟩:=actual_relative_stage_exact_model_old_marks hd hN hp hq E hE hb
    B Cb Jb hJb Ob Chb hOb hChb hy hyK hUB hVB hNe hPer hMin Sb Lb hFb hIb Gb
  obtain ⟨hOrig,hEnvA,hEnvB⟩:=GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRelativeStageResidues.actual_original_paired_relative_stage_phase_family hd hN hp (show 0<q by omega)
    ha hb hCut hx hy (norm_phaseAngle U) hPer hUA hUB
  exact ⟨hVa,hVb,hMa,hMb,hMatchA,hMatchB,hOrig,hEnvA,hEnvB,hRa,hRb⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13PairedRelativeStageOldMarkPacket

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13PairedOriginalStagePacket
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCharacteristicGapWidth (phaseAngle_ne_of_strict_turn)
open GeneralMultibrot.ActualGRStageSemicontinuity (stageZeroSurvivor)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.CanonicalFullContinuum (actualRayLandingPairs)
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets (ModelChart)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 8500000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_paired_original_stage_packet -/
theorem actual_paired_original_stage_packet {d N p q:ℕ}(hd:2≤d)(hN:0<N)(hp:0<p)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (A:TrackedReturn d hd a N)(B:TrackedReturn d hd b N)
    (Ca:ModelChart A)(Cb:ModelChart B)(Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=Ca.J z)(hJb:∀z,Jb z=Cb.J z)
    (Oa:TrackedReturn d hd a (N*p))(Ob:TrackedReturn d hd b (N*p))
    (Cha:TrackedReturn d hd a (N*(p*q)))(Chb:TrackedReturn d hd b (N*(p*q)))
    (hOa:littleFill Oa.L⊆littleFill A.L)(hOb:littleFill Ob.L⊆littleFill B.L)
    (hCha:littleFill Cha.L⊆littleFill Oa.L)(hChb:littleFill Chb.L⊆littleFill Ob.L)
    (S:Stage hd E a (N*p) q)(hbCopy:b∈S.copy)
    (hy:ExactPeriodicPoint d b y (N*p))
    (hYa:S.x∈criticalIter d a ''littleFill Cha.L)(hYb:y∈criticalIter d b ''littleFill Chb.L)
    (hU:S.A∈landingAngles d hd b y)(hV:S.B∈landingAngles d hd b y)
    (Sa:Stage hd E Ca.a p q)(Sb:Stage hd E Cb.a p q)
    (La:LittleReturn d Ca.a (p*q))(Lb:LittleReturn d Cb.a (p*q))
    (hFa:littleFill La=stageZeroSurvivor Sa Ca.a)(hFb:littleFill Lb=stageZeroSurvivor Sb Cb.a)
    (hIa:Ca.J '' littleFill Cha.L=littleFill La)(hIb:Cb.J '' littleFill Chb.L=littleFill Lb)
    {Ha Hb:ℝ}{Xa Xb:Set ℂ}(Ga:CellSystem hd Ca.a Ha La Xa)(Gb:CellSystem hd Cb.a Hb Lb Xb):
    let Va:=range (fun i:Fin p=>(criticalIter d a)^[N*(i.val+1)-1] S.x)
    let Vb:=range (fun i:Fin p=>(criticalIter d b)^[N*(i.val+1)-1] y)
    let Ma:=range (fun i:Fin p=>(criticalIter d Ca.a)^[i.val] Ga.y)
    let Mb:=range (fun i:Fin p=>(criticalIter d Cb.a)^[i.val] Gb.y)
    Va⊆littleFill A.L∧Vb⊆littleFill B.L∧Ca.J '' Va=Ma∧Cb.J '' Vb=Mb∧
      TrueGlobalMarkMatch hd a Ca.a Ca.J Va Ma∧TrueGlobalMarkMatch hd b Cb.a Cb.J Vb Mb∧
      Prod.fst '' actualRayLandingPairs hd a Va=Prod.fst '' actualRayLandingPairs hd b Vb∧
      Prod.fst '' actualRayLandingPairs hd a Va⊆eventualPhaseSet d 0 ((N*p)*q)∧
      Prod.fst '' actualRayLandingPairs hd b Vb⊆eventualPhaseSet d 0 ((N*p)*q)∧
      (∀i:Fin p,Ca.J ((criticalIter d a)^[N*(i.val+1)-1] S.x)=(criticalIter d Ca.a)^[i.val] Ga.y)∧
      (∀i:Fin p,Cb.J ((criticalIter d b)^[N*(i.val+1)-1] y)=(criticalIter d Cb.a)^[i.val] Gb.y)∧
      ∃Band:Fin (p*q)→OriginalRawRankBand hd a A.L,
      ∃Mate:∀i,OriginalRankBandMate B.L (Band i) (p*q),
        ∀i,(Band i).n=p*q∧(Band i).m=N*(p*q)-(N*(i.val+1)-1)∧
          (Band i).y=S.x∧(Band i).A=S.A∧(Band i).B=S.B∧(Band i).H=1∧
          (Mate i).y=y∧(Mate i).t=N*(i.val+1)-1∧(Mate i).k=i.val+1∧
          (Band i).F=(criticalIter d a)^[N*(i.val+1)] ''littleFill Cha.L∧
          (Mate i).F=(criticalIter d b)^[N*(i.val+1)] ''littleFill Chb.L∧
          (∃j:Fin d,(Band i).R.x j=(criticalIter d a)^[N*(i.val+1)-1] S.x)∧
          ∃j:Fin d,(Mate i).R.x j=(criticalIter d b)^[N*(i.val+1)-1] y:=by
  classical
  intro Va Vb Ma Mb
  have hNe:phaseAngle S.A≠phaseAngle S.B:=phaseAngle_ne_of_strict_turn S.AB S.B1
  obtain ⟨hVa,hVb,hIa',hIb',hMatchA,hMatchB,hP,hEnvA,hEnvB,hAnchA,hAnchB⟩:=
    GeneralMultibrot.FullFiberSpecialized.ActualB13PairedRelativeStageOldMarkPacket.actual_paired_relative_stage_old_mark_packet hd hN hp hq E hE ha hb hCut A B Ca Cb Ja Jb hJa hJb
      Oa Ob Cha Chb hOa hOb hCha hChb S.xExact hy hYa hYb S.aLeft S.aRight hU hV hNe S.AP S.AM
      Sa Sb La Lb hFa hFb hIa hIb Ga Gb
  have eA:range (fun i:Fin p=>(criticalIter d a)^[N*(i.val+1)] ((criticalIter d a)^[N*p-1] S.x))=Va:=by
    dsimp[Va];congr 1;funext i;exact actual_original_relative_value_residue hN hp S.xExact.periodic.2 i.val
  have eB:range (fun i:Fin p=>(criticalIter d b)^[N*(i.val+1)] ((criticalIter d b)^[N*p-1] y))=Vb:=by
    dsimp[Vb];congr 1;funext i;exact actual_original_relative_value_residue hN hp hy.periodic.2 i.val
  rw[eA] at hVa hIa' hMatchA hP hEnvA
  rw[eB] at hVb hIb' hMatchB hP hEnvB
  let Cha':TrackedReturn d hd a ((N*p)*q):=(Nat.mul_assoc N p q).symm ▸ Cha
  let Chb':TrackedReturn d hd b ((N*p)*q):=(Nat.mul_assoc N p q).symm ▸ Chb
  have hCastA:littleFill Cha'.L=littleFill Cha.L:=actual_tracked_return_little_fill_period_cast (Nat.mul_assoc N p q).symm Cha
  have hCastB:littleFill Chb'.L=littleFill Chb.L:=actual_tracked_return_little_fill_period_cast (Nat.mul_assoc N p q).symm Chb
  have hbnd(i:Fin (p*q)):=actual_original_paired_stage_rank_bands (M:=p*q) hd hN E hE ha hb S hbCopy A B Cha' Chb'
    (by rw[hCastA];exact hCha.trans hOa) (by rw[hCastB];exact hChb.trans hOb)
    (by rwa[hCastA]) (by rwa[hCastB]) hU (show (0:ℝ)<1 by norm_num) i (by omega)
  choose Band Mate hm using hbnd
  exact ⟨hVa,hVb,hIa',hIb',hMatchA,hMatchB,hP,hEnvA,hEnvB,hAnchA,hAnchB,Band,Mate,
    fun i=>by simpa only[hCastA,hCastB] using hm i⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13PairedOriginalStagePacket

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13ShiftedOriginalStageOrigins
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualALHybridCompleteMarks
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.CanonicalFullContinuum (actualRayLandingPairs)
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets (ModelChart)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 7600000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_shifted_origin_packet -/
theorem actual_shifted_origin_packet {d N:ℕ}(hd:2≤d)(hN:0<N)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {A:TrackedReturn d hd a N}{B:TrackedReturn d hd b N}
    {Ca:ModelChart A}{Cb:ModelChart B}(Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=Ca.J z)(hJb:∀z,Jb z=Cb.J z)
    {bound:ℕ}{Ba Bb:ℝ}{Ta:Tower hd Ca.a bound Ba}{Tb:Tower hd Cb.a bound Bb}
    {hp:∀n,Ta.p n=Tb.p n}{j:ℕ}(O:ActualShiftedOriginStageData (E:=E) A B Ca Cb Ta Tb hp j):
    Nonempty (ActualShiftedOriginPacket O):=by
  classical
  let p:=actualOriginP Ta j
  let q:=actualOriginQ Ta j
  have hp0:0<p:=by cases j <;> simp only[p,actualOriginP] <;> first | exact Nat.one_pos | exact Ta.p_pos _
  have hProd:p*q=Ta.p j:=actual_origin_period_product Ta j
  have hProdB:p*q=Tb.p j:=hProd.trans (hp j)
  have hOa:(N*p)*q=N*(p*q):=Nat.mul_assoc _ _ _
  let physA:LittleReturn d a ((N*p)*q):=hOa.symm ▸ O.newA.L
  let physB:LittleReturn d b ((N*p)*q):=hOa.symm ▸ O.newB.L
  have hCastA:littleFill physA=littleFill O.newA.L:=actual_littleFill_period_cast hOa.symm _
  have hCastB:littleFill physB=littleFill O.newB.L:=actual_littleFill_period_cast hOa.symm _
  obtain ⟨hX,y,hy,hyIn,hU,hV⟩:=actual_stage_anchors_from_exact_physical_fills hd E hE hb O.phys O.physB physA physB
    (O.physFillA.trans hCastA.symm) (O.physFillB.trans hCastB.symm)
  rw[hCastA] at hX
  rw[hCastB] at hyIn
  let La:LittleReturn d Ca.a (p*q):=hProd.symm ▸ Ta.L j
  let Lb:LittleReturn d Cb.a (p*q):=hProdB.symm ▸ Tb.L j
  have hLa:littleFill La=littleFill (Ta.L j):=actual_littleFill_period_cast hProd.symm _
  have hLb:littleFill Lb=littleFill (Tb.L j):=actual_littleFill_period_cast hProdB.symm _
  let Ga:=actual_cell_system_cast hProd.symm rfl (Ta.cell j)
  let Gb:=actual_cell_system_cast hProdB.symm rfl (Tb.cell j)
  have hGa:Ga.y=(Ta.cell j).y:=actual_cell_system_cast_anchor hProd.symm rfl (Ta.cell j)
  have hGb:Gb.y=(Tb.cell j).y:=actual_cell_system_cast_anchor hProdB.symm rfl (Tb.cell j)
  obtain ⟨hXA,hYB,hIa,hIb,hMA,hMB,hPh,hEnvA,hEnvB,hAnchorA,hAnchorB,Band,Mate,hMeta⟩:=
    GeneralMultibrot.FullFiberSpecialized.ActualB13PairedOriginalStagePacket.actual_paired_original_stage_packet hd hN hp0 O.qge E hE ha hb hCut A B Ca Cb Ja Jb hJa hJb
      O.oldA O.oldB O.newA O.newB O.oldSubA O.oldSubB O.newSubA O.newSubB O.phys O.physB
      hy hX hyIn hU hV O.modelA O.modelB La Lb (hLa.trans O.modelFillA.symm) (hLb.trans O.modelFillB.symm)
      (O.mapFillA.trans hLa.symm) (O.mapFillB.trans hLb.symm) Ga Gb
  rw[hGa] at hMA hAnchorA
  rw[hGb] at hMB hAnchorB
  let B':Fin (Ta.p j)→OriginalRawRankBand hd a A.L:=fun i=>Band (Fin.cast hProd.symm i)
  let M':∀i,OriginalRankBandMate B.L (B' i) (Ta.p j):=fun i=>
    let M := Mate (Fin.cast hProd.symm i)
    ⟨M.y,M.hA,M.hB,M.hAB,M.hB1,M.hH,M.t,M.k,⟨M.hk.1, M.hk.2.trans_eq hProd⟩,
      M.ht,M.hm,M.hW,M.F,M.W,M.R,M.hW',M.hSub⟩
  refine ⟨⟨y,hy,hU,hV,hX,hyIn,_,_,rfl,rfl,hXA,hYB,hMA,hMB,hPh,hEnvA,hEnvB,hAnchorA,hAnchorB,B',M',?_⟩⟩
  intro i
  have h:=hMeta (Fin.cast hProd.symm i)
  -- All fields of the physical mate are invariant under changing
  -- only its upper mark-count parameter by this literal equality.
  exact ⟨h.1.trans hProd, h.2.1.trans (congrArg (fun m => N*m-(N*(i.val+1)-1)) hProd), h.2.2⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13ShiftedOriginalStageOrigins

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13ShiftedOriginPairedCellPhases
open Set Filter Topology Function Complex Metric Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 6000000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_original_iterated_anchor_portrait -/
theorem actual_original_iterated_anchor_portrait {d p Q:ℕ}(hd:2≤d)(hQ:0<Q)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    {A:ℝ}(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hFix:(phaseAngle A)^(d^Q)=phaseAngle A)(t:ℕ):
    actualLandedPhases d hd a ((criticalIter d a)^[t] x)=
      actualLandedPhases d hd b ((criticalIter d b)^[t] y):=by
  let u:ℂ:=(phaseAngle A)^(d^t)
  have hu:‖u‖=1:=by simp[u,norm_phaseAngle]
  have hp:u^(d^Q)=u:=by dsimp[u];rw[←pow_mul,Nat.mul_comm,pow_mul,hFix]
  have hLA:=image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle A) t hA
  have hLB:=image_ray_lands hd (globalChart d hd) hb.1 (norm_phaseAngle A) t hB
  have hx':ExactPeriodicPoint d a ((criticalIter d a)^[t] x) p:=exact_periodic_shift hx t
  have hy':ExactPeriodicPoint d b ((criticalIter d b)^[t] y) p:=exact_periodic_shift hy t
  have hAllA:actualLandedPhases d hd a ((criticalIter d a)^[t] x)⊆eventualPhaseSet d 0 Q:=by
    intro v hv
    have hm:cycleMultiplier d a ((criticalIter d a)^[t] x) p≠0:=
      norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 _ _ hx'.periodic)).ne')
    have h:=periodic_anchor_forces_every_landing_phase hd ha.1 hx' hm hQ hu hv.1 hLA hv.2 hp
    exact ⟨hv.1,by simpa only[pow_zero,pow_one] using h⟩
  have hAllB:actualLandedPhases d hd b ((criticalIter d b)^[t] y)⊆eventualPhaseSet d 0 Q:=by
    intro v hv
    have hm:cycleMultiplier d b ((criticalIter d b)^[t] y) p≠0:=
      norm_ne_zero_iff.1 ((zero_lt_one.trans (hb.2.1 _ _ hy'.periodic)).ne')
    have h:=periodic_anchor_forces_every_landing_phase hd hb.1 hy' hm hQ hu hv.1 hLB hv.2 hp
    exact ⟨hv.1,by simpa only[pow_zero,pow_one] using h⟩
  exact GeneralMultibrot.FullFiberSpecialized.ActualB13PairedTowerPhaseEnvelope.actual_periodic_portrait_eq_from_common_label hd hQ ha hb hCut hAllA hAllB ⟨hu,hLA⟩ ⟨hu,hLB⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13ShiftedOriginPairedCellPhases

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13ShiftedOriginPairedCellPhases
open Set Filter Topology Function Complex Metric Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 6000000

/- Source-local helper reproduced with unchanged private visibility, in fresh namespace. -/
private theorem cast_cell_fields {d p p':ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}
    (e:p=p'){L:LittleReturn d c p}{X:Set ℂ}(C:CellSystem hd c H L X):
    let C' := actual_cell_system_cast e rfl C
    C'.y = C.y ∧ C'.A = C.A ∧ C'.B = C.B := by
  cases e
  exact ⟨rfl,rfl,rfl⟩

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_shifted_origin_paired_cell_phases -/
theorem actual_shifted_origin_paired_cell_phases {d N:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (hJa:IsHomeomorph C.Ca.J)(hJb:IsHomeomorph C.Cb.J)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {bound:ℕ}{Ba Bb:ℝ}{Ta:Tower hd C.Ca.a bound Ba}{Tb:Tower hd C.Cb.a bound Bb}
    {hp:∀n,Ta.p n=Tb.p n}{j:ℕ}
    {O:ActualShiftedOriginStageData (E:=E) S.base.left S.base.right C.Ca C.Cb Ta Tb hp j}
    (F:ActualShiftedOriginPacket O):
    phaseAngle (Ta.cell j).A=phaseAngle (Tb.cell j).A∧
      phaseAngle (Ta.cell j).B=phaseAngle (Tb.cell j).B:=by
  let p:=actualOriginP Ta j
  let q:=actualOriginQ Ta j
  have hProd:p*q=Ta.p j:=actual_origin_period_product Ta j
  have hProdB:p*q=Tb.p j:=hProd.trans (hp j)
  let La:LittleReturn d C.Ca.a (p*q):=hProd.symm ▸ Ta.L j
  let Lb:LittleReturn d C.Cb.a (p*q):=hProdB.symm ▸ Tb.L j
  let Ga:=actual_cell_system_cast hProd.symm rfl (Ta.cell j)
  let Gb:=actual_cell_system_cast hProdB.symm rfl (Tb.cell j)
  have hGa:Ga.y=(Ta.cell j).y∧Ga.A=(Ta.cell j).A∧Ga.B=(Ta.cell j).B:=by
    exact cast_cell_fields hProd.symm (Ta.cell j)
  have hGb:Gb.y=(Tb.cell j).y∧Gb.A=(Tb.cell j).A∧Gb.B=(Tb.cell j).B:=by
    exact cast_cell_fields hProdB.symm (Tb.cell j)
  obtain ⟨hYₐ,kₐ,hAₐ,hBₐ⟩:=actual_cell_gap_same_physical_stage hd E hE O.modelA La
    ((actual_littleFill_period_cast hProd.symm _).trans O.modelFillA.symm) Ga
  obtain ⟨hYᵦ,kᵦ,hAᵦ,hBᵦ⟩:=actual_cell_gap_same_physical_stage hd E hE O.modelB Lb
    ((actual_littleFill_period_cast hProdB.symm _).trans O.modelFillB.symm) Gb
  have hYa:(Ta.cell j).y=O.modelA.x:=hGa.1.symm.trans hYₐ
  have hYb:(Tb.cell j).y=O.modelB.x:=hGb.1.symm.trans hYᵦ
  have hPortrait(i:Fin p):actualLandedPhases d hd C.Ca.a ((criticalIter d C.Ca.a)^[i.val] O.modelA.x)=
      actualLandedPhases d hd C.Cb.a ((criticalIter d C.Cb.a)^[i.val] O.modelB.x):=by
    let x:ℂ:=(criticalIter d a)^[N*(i.val+1)-1] O.phys.x
    let y:ℂ:=(criticalIter d b)^[N*(i.val+1)-1] F.y
    have hx:x∈F.X:=F.Xeq.symm ▸ mem_range_self i
    have hy:y∈F.Y:=F.Yeq.symm ▸ mem_range_self i
    have hAx:C.Ca.J x∈range (fun i:Fin p=>(criticalIter d C.Ca.a)^[i.val] (Ta.cell j).y):=
      (F.anchorA i).symm ▸ mem_range_self i
    have hBy:C.Cb.J y∈range (fun i:Fin p=>(criticalIter d C.Cb.a)^[i.val] (Tb.cell j).y):=
      (F.anchorB i).symm ▸ mem_range_self i
    have hOrig:=GeneralMultibrot.FullFiberSpecialized.ActualB13ShiftedOriginPairedCellPhases.actual_original_iterated_anchor_portrait hd O.phys.pos ha hb hCut
      O.phys.xExact F.yPer O.phys.aLeft F.yLandA O.phys.AP (N*(i.val+1)-1)
    have h:=actual_paired_model_vertex_full_portrait hd ha hb C P hAligned hJa hJb hα hβ hInfA hInfB
      F.Xsub F.Ysub hx hy hAx hBy F.matchA F.matchB hOrig
    have hxa:C.Ca.J x=(criticalIter d C.Ca.a)^[i.val] O.modelA.x:=(F.anchorA i).trans (by rw[hYa])
    have hyb:C.Cb.J y=(criticalIter d C.Cb.a)^[i.val] O.modelB.x:=(F.anchorB i).trans (by rw[hYb])
    rw[hxa,hyb] at h
    exact h
  have hAll(i:ℕ):landingAngles d hd C.Ca.a (orbitPoint d C.Ca.a O.modelA.x i)=
      landingAngles d hd C.Cb.a (orbitPoint d C.Cb.a O.modelB.x i):=by
    rw[actual_periodic_orbit_mod_residue O.modelA.xExact i,actual_periodic_orbit_mod_residue O.modelB.xExact i]
    have h:=hPortrait ⟨i%p,Nat.mod_lt _ O.modelA.xExact.1⟩
    ext θ
    constructor
    · intro hθ
      have hv:phaseAngle θ∈actualLandedPhases d hd C.Ca.a ((criticalIter d C.Ca.a)^[i%p] O.modelA.x):=
        ⟨norm_phaseAngle _,hθ⟩
      rw[h] at hv
      exact hv.2
    · intro hθ
      have hv:phaseAngle θ∈actualLandedPhases d hd C.Cb.a ((criticalIter d C.Cb.a)^[i%p] O.modelB.x):=
        ⟨norm_phaseAngle _,hθ⟩
      rw[←h] at hv
      exact hv.2
  obtain ⟨k,hA,hB⟩:=actual_common_model_characteristic_gap hE O.modelA O.modelB hAll
  constructor
  · rw[←hGa.2.1,←hGb.2.1,hAₐ,hAᵦ,hA]
    simp only[phaseAngle_add_int]
  · rw[←hGa.2.2,←hGb.2.2,hBₐ,hBᵦ,hB]
    simp only[phaseAngle_add_int]

end GeneralMultibrot.FullFiberSpecialized.ActualB13ShiftedOriginPairedCellPhases

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13RigidityFromExactShiftedOriginalStageOrigins
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder (phaseAngle)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 15000000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_bounded_retained_rigidity_from_exact_shifted_original_stages -/
theorem actual_bounded_retained_rigidity_from_exact_shifted_original_stages
    {d N:ℕ}(hd:2≤d)(hN:0<N)
    (Ext:ExteriorData d)(hExt:∀c,Ext.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {Ccap:ℝ}(hCcap:1≤Ccap)(Control:FixedRankPatchControl hd a b C.Ca.a C.Cb.a Ja Jb Ccap)
    {bound:ℕ}{Ba Bb:ℝ}
    (Ta:Tower hd C.Ca.a bound Ba)(Tb:Tower hd C.Cb.a bound Bb)
    (hp:∀n,Ta.p n=Tb.p n)(hq:∀n,Ta.q n=Tb.q n)
    (O:∀j,ActualShiftedOriginStageData (E:=Ext) S.base.left S.base.right C.Ca C.Cb Ta Tb hp j)
    (hX0A:Ta.X₀={(Ta.cell 0).y})(hX0B:Tb.X₀={(Tb.cell 0).y})
    (hYA:∀n,Ta.y n=(Ta.cell (n+1)).y)(hYB:∀n,Tb.y n=(Tb.cell (n+1)).y)
    (haB:C.Ca.a∈frontier (multibrotSet d))
    (hBA:0<Ba)(hBB:0<Bb){Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    C.Ca.a=C.Cb.a:=by
  classical
  let D(j:ℕ):ActualShiftedOriginPacket (O j):=
    Classical.choice (GeneralMultibrot.FullFiberSpecialized.ActualB13ShiftedOriginalStageOrigins.actual_shifted_origin_packet hd hN Ext hExt ha hb hCut Ja Jb hJa hJb (O j))
  have hJa':IsHomeomorph C.Ca.J:=by
    rw[←show (Ja:ℂ→ℂ)=C.Ca.J from funext hJa];exact Ja.isHomeomorph
  have hJb':IsHomeomorph C.Cb.J:=by
    rw[←show (Jb:ℂ→ℂ)=C.Cb.J from funext hJb];exact Jb.isHomeomorph
  have hInfA':Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α):=by simpa only[←hJa] using hInfA
  have hInfB':Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β):=by simpa only[←hJb] using hInfB
  have hCells(j:ℕ):phaseAngle (Ta.cell j).A=phaseAngle (Tb.cell j).A∧
      phaseAngle (Ta.cell j).B=phaseAngle (Tb.cell j).B:=
    GeneralMultibrot.FullFiberSpecialized.ActualB13ShiftedOriginPairedCellPhases.actual_shifted_origin_paired_cell_phases hd Ext hExt ha hb hCut C P hAligned hJa' hJb' hα hβ hInfA' hInfB' (D j)
  have hPhA(n:ℕ):phaseAngle (Ta.cell (n+1)).A=phaseAngle (Tb.cell (n+1)).A:=(hCells (n+1)).1
  have hPhB(n:ℕ):phaseAngle (Ta.cell (n+1)).B=phaseAngle (Tb.cell (n+1)).B:=(hCells (n+1)).2
  have h:=actual_canonical_cell_seed_common_landing Ta Tb hPhA
  obtain ⟨Q⟩:=actual_select_retained_pair_canonical_seed Ta Tb C.Ca.ha C.Cb.ha hp hq hPhA hBA hBB hLs0 hLs
  have hPhase(n:ℕ):phaseAngle (Q.Sa.seedAngle n)=phaseAngle (Q.Sb.seedAngle n):=by rw[Q.hSa,Q.hSb]
  apply actual_canonical_selected_pair_rigidity Q haB hPhA hBA hBB hLs0 hLs Control
  intro Control' _ _ _ _ _ _ J
  exact GeneralMultibrot.FullFiberSpecialized.ActualB13CanonicalDictionaryFromShiftedOriginPackets.actual_canonical_dictionary_from_shifted_origin_packets hd hN Ext hExt ha hb C P hCut hAligned Ja Jb hJa hJb
    hQA hQB hα hβ hInfA hInfB hCcap Control' Q.Sa Q.Sb Q.TA Q.TB hp O D hX0A hX0B hYA hYB
    hPhase hPhA hPhB h.2.2.1 h.2.2.2

end GeneralMultibrot.FullFiberSpecialized.ActualB13RigidityFromExactShiftedOriginalStageOrigins

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13RigidityFromActualALSource
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 15000000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_bounded_retained_rigidity_from_actual_AL_source -/
theorem actual_bounded_retained_rigidity_from_actual_AL_source
    {d N:ℕ}(hd:2≤d)(hN:0<N)
    (Ext:ExteriorData d)(hExt:∀c,Ext.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {Ccap:ℝ}(hCcap:1≤Ccap)(Control:FixedRankPatchControl hd a b C.Ca.a C.Cb.a Ja Jb Ccap)
    {bound:ℕ}{Ba Bb:ℝ}
    (T:PhysicalTower d hd Ext a b N)
    (Ua:BoundedTower hd Ext C.Ca.a bound)(Ub:BoundedTower hd Ext C.Cb.a bound)
    (Ta:Tower hd C.Ca.a bound Ba)(Tb:Tower hd C.Cb.a bound Bb)
    (hpA:∀j,Ta.p j=towerPeriod 1 T.q (j+1))(hpB:∀j,Tb.p j=towerPeriod 1 T.q (j+1))
    (hqA:∀j,Ta.q j=T.q (j+1))(hqB:∀j,Tb.q j=T.q (j+1))
    (hUaP:Ua.period=towerPeriod 1 T.q)(hUbP:Ub.period=towerPeriod 1 T.q)
    (hUaQ:Ua.relative=T.q)(hUbQ:Ub.relative=T.q)
    (hModelA:∀j,littleFill (Ta.L j)=Ua.zero j)(hModelB:∀j,littleFill (Tb.L j)=Ub.zero j)
    (hImageA:∀j,Ua.zero j=C.Ca.J ''stageZeroSurvivor (T.stage j).S a)
    (hImageB:∀j,Ub.zero j=C.Cb.J ''stageZeroSurvivor (T.stage j).S b)
    (Ra:∀j,TrackedReturn d hd a (towerPeriod N T.q j))
    (Rb:∀j,TrackedReturn d hd b (towerPeriod N T.q j))
    (hA0:littleFill (Ra 0).L=littleFill S.base.left.L)(hB0:littleFill (Rb 0).L=littleFill S.base.right.L)
    (hNestA:∀j,littleFill (Ra (j+1)).L⊆littleFill (Ra j).L)
    (hNestB:∀j,littleFill (Rb (j+1)).L⊆littleFill (Rb j).L)
    (hRa:∀j,stageZeroSurvivor (T.stage j).S a=littleFill (Ra (j+1)).L)
    (hRb:∀j,stageZeroSurvivor (T.stage j).S b=littleFill (Rb (j+1)).L)
    (hX0A:Ta.X₀={(Ta.cell 0).y})(hX0B:Tb.X₀={(Tb.cell 0).y})
    (hYA:∀n,Ta.y n=(Ta.cell (n+1)).y)(hYB:∀n,Tb.y n=(Tb.cell (n+1)).y)
    (haB:C.Ca.a∈frontier (multibrotSet d))
    (hBA:0<Ba)(hBB:0<Bb){Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    C.Ca.a=C.Cb.a:=by

  classical
  obtain ⟨O⟩:=actual_shifted_origin_stages_from_actual_AL_source (Ca:=C.Ca) (Cb:=C.Cb)
    T Ua Ub Ta Tb hpA hpB hqA hUaP hUbP hUaQ hUbQ hModelA hModelB hImageA hImageB
    Ra Rb hA0 hB0 hNestA hNestB hRa hRb
  exact GeneralMultibrot.FullFiberSpecialized.ActualB13RigidityFromExactShiftedOriginalStageOrigins.actual_bounded_retained_rigidity_from_exact_shifted_original_stages hd hN Ext hExt ha hb C P hCut hAligned
    Ja Jb hJa hJb hQA hQB hα hβ hInfA hInfB hCcap Control Ta Tb
    (fun n=>(hpA n).trans (hpB n).symm) (fun n=>(hqA n).trans (hqB n).symm)
    O hX0A hX0B hYA hYB haB hBA hBB hLs0 hLs

end GeneralMultibrot.FullFiberSpecialized.ActualB13RigidityFromActualALSource

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13RigidityFromActualALOriginalBoundary
open Set Filter Topology Metric Complex Function Bornology MeasureTheory
open GeneralMultibrot.ActualAKLSPhysicalModelEquality
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 15000000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_bounded_retained_rigidity_from_actual_AL_original_boundary -/
theorem actual_bounded_retained_rigidity_from_actual_AL_original_boundary
    {d N:ℕ}(hd:2≤d)(hN:0<N)
    (Ext:ExteriorData d)(hExt:∀c,Ext.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {Ccap:ℝ}(hCcap:1≤Ccap)(Control:FixedRankPatchControl hd a b C.Ca.a C.Cb.a Ja Jb Ccap)
    {bound:ℕ}{Ba Bb:ℝ}
    (T:PhysicalTower d hd Ext a b N)
    (Ua:BoundedTower hd Ext C.Ca.a bound)(Ub:BoundedTower hd Ext C.Cb.a bound)
    (Ta:Tower hd C.Ca.a bound Ba)(Tb:Tower hd C.Cb.a bound Bb)
    (hpA:∀j,Ta.p j=towerPeriod 1 T.q (j+1))(hpB:∀j,Tb.p j=towerPeriod 1 T.q (j+1))
    (hqA:∀j,Ta.q j=T.q (j+1))(hqB:∀j,Tb.q j=T.q (j+1))
    (hUaP:Ua.period=towerPeriod 1 T.q)(hUbP:Ub.period=towerPeriod 1 T.q)
    (hUaQ:Ua.relative=T.q)(hUbQ:Ub.relative=T.q)
    (hModelA:∀j,littleFill (Ta.L j)=Ua.zero j)(hModelB:∀j,littleFill (Tb.L j)=Ub.zero j)
    (hImageA:∀j,Ua.zero j=C.Ca.J ''stageZeroSurvivor (T.stage j).S a)
    (hImageB:∀j,Ub.zero j=C.Cb.J ''stageZeroSurvivor (T.stage j).S b)
    (Ra:∀j,TrackedReturn d hd a (towerPeriod N T.q j))
    (Rb:∀j,TrackedReturn d hd b (towerPeriod N T.q j))
    (hA0:littleFill (Ra 0).L=littleFill S.base.left.L)(hB0:littleFill (Rb 0).L=littleFill S.base.right.L)
    (hNestA:∀j,littleFill (Ra (j+1)).L⊆littleFill (Ra j).L)
    (hNestB:∀j,littleFill (Rb (j+1)).L⊆littleFill (Rb j).L)
    (hRa:∀j,stageZeroSurvivor (T.stage j).S a=littleFill (Ra (j+1)).L)
    (hRb:∀j,stageZeroSurvivor (T.stage j).S b=littleFill (Rb (j+1)).L)
    (hX0A:Ta.X₀={(Ta.cell 0).y})(hX0B:Tb.X₀={(Tb.cell 0).y})
    (hYA:∀n,Ta.y n=(Ta.cell (n+1)).y)(hYB:∀n,Tb.y n=(Tb.cell (n+1)).y)
    (haB:a∈frontier (multibrotSet d))
    (hHybridA:∀ᵐ z:ℂ,z∈littleFill S.base.left.L→DifferentiableAt ℂ Ja z)
    (hBA:0<Ba)(hBB:0<Bb){Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    C.Ca.a=C.Cb.a:=by

  classical
  have hModelBoundary: C.Ca.a∈frontier (multibrotSet d):=
    (actual_tracked_grand_contact_model_frontier hd hN ha haB S.base.left C.Ca Ja hJa hQA hHybridA).1
  exact GeneralMultibrot.FullFiberSpecialized.ActualB13RigidityFromActualALSource.actual_bounded_retained_rigidity_from_actual_AL_source hd hN Ext hExt ha hb C P hCut hAligned
    Ja Jb hJa hJb hQA hQB hα hβ hInfA hInfB hCcap Control T Ua Ub Ta Tb hpA hpB hqA hqB
    hUaP hUbP hUaQ hUbQ hModelA hModelB hImageA hImageB Ra Rb hA0 hB0 hNestA hNestB hRa hRb
    hX0A hX0B hYA hYB hModelBoundary hBA hBB hLs0 hLs

end GeneralMultibrot.FullFiberSpecialized.ActualB13RigidityFromActualALOriginalBoundary

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSSatelliteNetworkRigidity
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualAKLSSharedNormalizedCharts GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualAKLSCyclePhaseGerms GeneralMultibrot.ActualAKLSSatellitePhaseNetwork
open GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed GeneralMultibrot.ActualAKLSPhaseNetworkRigidity
open GeneralMultibrot.ActualAKLSContactModelAlignment GeneralMultibrot.ActualAKLSPhysicalModelQC
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualAKLSSatelliteNetworkRigidityCore
open GeneralMultibrot.ActualAKLSSatelliteNetworkRigidity
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2000000

/- Exact original declaration: GeneralMultibrot.ActualAKLSSatelliteNetworkRigidity.actual_original_plane_satellite_terminal_of_model_QC -/
theorem actual_original_plane_satellite_terminal_of_model_QC {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)(haB:a∈frontier (multibrotSet d))
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (Pa:TrackedReturn d hd a p)(Pb:TrackedReturn d hd b p)
    {S:StrongPairedReturn d hd a b (p*q)}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hNestA:littleFill S.base.left.L⊆littleFill Pa.L)
    (hNestB:littleFill S.base.right.L⊆littleFill Pb.L)
    (hxK:x∈littleFill S.base.left.L)(hyK:y∈littleFill S.base.right.L)
    {A:ℝ}(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hQB:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {M:ℂ→ℂ}{bM:NoWanderingDomains.BeltramiCoeff}
    (hM:NoWanderingDomains.IsQCAnalytic M bM)(hM0:M 0=0)
    (hMC:∀z:ℂ,M (criticalIter d C.Ca.a z)=criticalIter d C.Cb.a (M z))
    {ω:ℂ}(hRay:∀w:ℂ,‖w‖=1→∀t>0,
      M (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a w t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (ω*w) t)
    (hLabels:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Hb m w=ω*P.Ha m w):a=b:=by
  exact GeneralMultibrot.FullFiberSpecialized.ActualAKLSSatelliteNetworkRigidityCore.actual_original_plane_satellite_terminal_of_model_QC_core hd hq
    (fun {_ _} ha hb P=>actual_phase_network_seed ha hb P) ha hb hCut haB hx hy Pa Pb C P
    hNestA hNestB hxK hyK hA hB hAP hAM hQA hQB hα hβ hInf hInG hM hM0 hMC hRay hLabels

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSSatelliteNetworkRigidity

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRigidityFromEqualModelAfterRawStep
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualAKLSSatelliteNetworkRigidity GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 5200000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_original_rigidity_from_equal_models_after_raw_step -/
theorem actual_original_rigidity_from_equal_models_after_raw_step {d p n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)(haB:a∈frontier (multibrotSet d))
    (Prev:StrongPairedReturn d hd a b p)(S:StrongPairedReturn d hd a b n)
    (hStep:ActualSatelliteStep hd (⟨p,Prev⟩:PairState d hd a b) ⟨n,S⟩)
    (C:SharedRelativeCharts S)(P:PhaseFamily C)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hQB:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (hAligned:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Ha m w=P.Hb m w)
    (hEq:C.Ca.a=C.Cb.a):a=b:=by
  obtain ⟨q,hq,hn,hNestA,hNestB,x,hxK,y,hyK,hx,hy,A,B,hA,hB,hB1,hAP,hAM,_,_,_,_⟩:=hStep
  change n=p*q at hn
  subst n
  obtain ⟨bI,hI⟩:=qc_affine (a:=1) one_ne_zero 0
  have hM:NoWanderingDomains.IsQCAnalytic (id:ℂ→ℂ) bI:=by
    change NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>z) bI
    simpa using hI
  have hMC:∀z:ℂ,id (criticalIter d C.Ca.a z)=criticalIter d C.Cb.a (id z):=by
    intro z;simpa only[id_eq,hEq]
  have hRay:∀w:ℂ,‖w‖=1→∀t>0,
      id (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a w t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a ((1:ℂ)*w) t:=by
    intro w hw t ht
    simp only[id_eq,hEq,one_mul]
  exact GeneralMultibrot.FullFiberSpecialized.ActualAKLSSatelliteNetworkRigidity.actual_original_plane_satellite_terminal_of_model_QC hd hq ha hb hCut haB hx hy
    Prev.base.left Prev.base.right C P hNestA hNestB hxK hyK hA.1 hB.1 hAP hAM
    hQA hQB hα hβ hInf hInG hM rfl hMC hRay
    (fun m w hw=>by simpa only[one_mul] using (hAligned m w hw).symm)

end GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRigidityFromEqualModelAfterRawStep

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRigidityFromEqualModelAfterRawStep
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualAKLSSatelliteNetworkRigidity GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 5200000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_original_rigidity_from_equal_models_in_raw_tower -/
theorem actual_original_rigidity_from_equal_models_in_raw_tower {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)(haB:a∈frontier (multibrotSet d))
    (s:ℕ→PairState d hd a b)(hs:∀j,ActualSatelliteStep hd (s j) (s (j+1)))
    (j:ℕ)(C:SharedRelativeCharts (s (j+1)).2)(P:PhaseFamily C)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hQB:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (hAligned:∀m w,w∈physicalFullPulledPhases (s (j+1)).2.base.left m C.x→P.Ha m w=P.Hb m w)
    (hEq:C.Ca.a=C.Cb.a):a=b:=
  GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRigidityFromEqualModelAfterRawStep.actual_original_rigidity_from_equal_models_after_raw_step hd ha hb hCut haB
    (s j).2 (s (j+1)).2 (hs j) C P hQA hQB hα hβ hInf hInG hAligned hEq

end GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRigidityFromEqualModelAfterRawStep

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRigidityFromALOriginWidths
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatelliteCensus GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 7000000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_original_rigidity_from_AL_origin_widths -/
theorem actual_original_rigidity_from_AL_origin_widths {d bound:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(haB:a∈frontier (multibrotSet d))
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (s:ℕ→PairState d hd a b)(hs:∀i,ActualSatelliteStep hd (s i) (s (i+1)))
    (j:ℕ)(C:SharedRelativeCharts (s (j+1)).2)(P:PhaseFamily C)
    (hAligned:∀n w,w∈physicalFullPulledPhases (s (j+1)).2.base.left n C.x→P.Ha n w=P.Hb n w)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (Bornology.cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (Bornology.cobounded ℂ) (𝓝 β))
    (hHybrid:∀ᵐ z:ℂ,z∈littleFill (s (j+1)).2.base.left.L→DifferentiableAt ℂ Ja z)
    (O:ActualBoundedRawTailALOrigin (bound:=bound) (E:=E) s j C)
    {Ba Bb:ℝ}(hBa:0<Ba)(hBb:0<Bb)
    (MA:∀n,MarkedSystem {z:ℂ|greenPotential d C.Ca.a z<1}
      (actualFlower (p:=towerPeriod 1 O.Ua.relative (n+1)) (q:=O.Ua.relative (n+1)) (O.Sa (n+1)).P.L))
    (MB:∀n,MarkedSystem {z:ℂ|greenPotential d C.Cb.a z<1}
      (actualFlower (p:=towerPeriod 1 O.Ub.relative (n+1)) (q:=O.Ub.relative (n+1)) (O.Sb (n+1)).P.L))
    (hWidthA:∀n,((MA n).h (some ⟨towerPeriod 1 O.Ua.relative (n+1)-1,
      by have h:0<towerPeriod 1 O.Ua.relative (n+1):=(O.Aa (n+1)).per.1;omega⟩))⁻¹≤Ba)
    (hWidthB:∀n,((MB n).h (some ⟨towerPeriod 1 O.Ub.relative (n+1)-1,
      by have h:0<towerPeriod 1 O.Ub.relative (n+1):=(O.Ab (n+1)).per.1;omega⟩))⁻¹≤Bb):a=b:=by
  classical
  obtain ⟨Ta,hPa,hqa,hXa,hX0a,hyA,_,hFillA,hCellA,hpa,_⟩:=
    actual_metric_tower_from_same_AL_stages_exact_anchor O.Ua hE O.Sa O.Aa O.baseA O.anchorA O.nextA MA hWidthA
  obtain ⟨Tb,hPb,hqb,hXb,hX0b,hyB,_,hFillB,hCellB,hpb,_⟩:=
    actual_metric_tower_from_same_AL_stages_exact_anchor O.Ub hE O.Sb O.Ab O.baseB O.anchorB O.nextB MB hWidthB
  have hpA(n:ℕ):Ta.p n=towerPeriod 1 O.T.q (n+1):=by rw[hpa,O.relativeA]
  have hpB(n:ℕ):Tb.p n=towerPeriod 1 O.T.q (n+1):=by rw[hpb,O.relativeB]
  have hqA(n:ℕ):Ta.q n=O.T.q (n+1):=by rw[hqa,O.relativeA]
  have hqB(n:ℕ):Tb.q n=O.T.q (n+1):=by rw[hqb,O.relativeB]
  obtain ⟨Control⟩:=actual_fixed_rank_patch_control hd ha.1 hb.1 C.Ca.ha.1 C.Cb.ha.1 Ja Jb 1
  obtain ⟨Ls,hLs⟩:=Real.smoothTransition.exists_forall_norm_deriv_le
  have hLs0:0≤Ls:=(norm_nonneg _).trans (hLs 0)
  have hEq:C.Ca.a=C.Cb.a:=GeneralMultibrot.FullFiberSpecialized.ActualB13RigidityFromActualALOriginalBoundary.actual_bounded_retained_rigidity_from_actual_AL_original_boundary
    hd (s (j+1)).2.base.hn E hE ha hb C P hCut hAligned Ja Jb hJa hJb hQA hQB hα hβ hInfA hInfB
    le_rfl Control O.T O.Ua O.Ub Ta Tb hpA hpB hqA hqB O.periodA O.periodB O.relativeA O.relativeB
    hFillA hFillB O.imageA O.imageB O.Ra O.Rb O.rootFillA O.rootFillB O.nestA O.nestB O.physicalFillA O.physicalFillB
    hX0a hX0b hyA hyB haB hHybrid hBa hBb hLs0 hLs
  have hQA':NoWanderingDomains.IsQCAnalytic C.Ca.J βa:=by simpa only [show (Ja : ℂ → ℂ) = C.Ca.J from funext hJa] using hQA
  have hQB':NoWanderingDomains.IsQCAnalytic C.Cb.J βb:=by simpa only [show (Jb : ℂ → ℂ) = C.Cb.J from funext hJb] using hQB
  have hInfA':Tendsto (fun z:ℂ=>C.Ca.J z/z) (Bornology.cobounded ℂ) (𝓝 α):=by simpa only[hJa] using hInfA
  have hInfB':Tendsto (fun z:ℂ=>C.Cb.J z/z) (Bornology.cobounded ℂ) (𝓝 β):=by simpa only[hJb] using hInfB
  exact GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRigidityFromEqualModelAfterRawStep.actual_original_rigidity_from_equal_models_in_raw_tower hd ha hb hCut haB s hs j C P
    hQA' hQB' hα hβ hInfA' hInfB' hAligned hEq

end GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRigidityFromALOriginWidths

namespace GeneralMultibrot.FullFiberSpecialized.ActualH4BalancedRawTailDirectRigidity
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatelliteCensus GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualGRStageSemicontinuity (stageZeroSurvivor)
open GeneralMultibrot.ActualALBoundedModelCellTower
open GeneralMultibrot.PreperiodicParameterLanding (canonicalExteriorData canonicalExteriorData_eq)
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 6500000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_bounded_exact_raw_tail_rigidity_from_balanced_only -/
theorem actual_bounded_exact_raw_tail_rigidity_from_balanced_only {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (haB:a∈frontier (multibrotSet d))(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (V:ℕ→MixedState d hd a b)
    (N:ℕ)(T:PhysicalTower d hd (canonicalExteriorData d hd) a b (V N).1)
    (hRaw:∀i,ActualSatelliteStep hd (V (N+i)) (V (N+i+1)))
    (hPer:∀i,towerPeriod (V N).1 T.q i=(V (N+i)).1)
    (hFillA:∀i,stageZeroSurvivor (T.stage i).S a=littleFill (V (N+i+1)).2.base.left.L)
    (hFillB:∀i,stageZeroSurvivor (T.stage i).S b=littleFill (V (N+i+1)).2.base.right.L)
    (hBound:∃bound:ℕ,∀i,T.q i≤bound):a=b:=by
  classical
  obtain ⟨bound,hBound⟩:=hBound
  let E:=canonicalExteriorData d hd
  have hE:=canonicalExteriorData_eq d hd
  let s:ℕ→PairState d hd a b:=fun i=>V (N+i)
  have hs:∀i,ActualSatelliteStep hd (s i) (s (i+1)):=by
    intro i
    change ActualSatelliteStep hd (V (N+i)) (V (N+(i+1)))
    rw [show N+(i+1)=N+i+1 by omega]
    exact hRaw i
  have hPer':∀i,towerPeriod (s 0).1 T.q i=(s i).1:=by
    intro i
    change towerPeriod (V N).1 T.q i=(V (N+i)).1
    exact hPer i
  have hFillA':∀i,stageZeroSurvivor (T.stage i).S a=littleFill (s (i+1)).2.base.left.L:=by
    intro i
    change stageZeroSurvivor (T.stage i).S a=littleFill (V (N+(i+1))).2.base.left.L
    rw [show N+(i+1)=N+i+1 by omega]
    exact hFillA i
  have hFillB':∀i,stageZeroSurvivor (T.stage i).S b=littleFill (s (i+1)).2.base.right.L:=by
    intro i
    change stageZeroSurvivor (T.stage i).S b=littleFill (V (N+(i+1))).2.base.right.L
    rw [show N+(i+1)=N+i+1 by omega]
    exact hFillB i
  obtain ⟨C,P,_,hAligned,bA,bB,α,β,hAQ,hBQ,hα,hβ,hAi,hBi,hHA,hHB⟩:=
    GeneralMultibrot.FullFiberSpecialized.ActualB13AlignedMainIdentityHybridCharts.actual_main_identity_aligned_hybrid_charts hd ha hb hCut (s (0+1))
  let Ja:=hAQ.1.1.homeomorph C.Ca.J
  let Jb:=hBQ.1.1.homeomorph C.Cb.J
  have hJa(z:ℂ):Ja z=C.Ca.J z:=IsHomeomorph.homeomorph_apply _ _ _
  have hJb(z:ℂ):Jb z=C.Cb.J z:=IsHomeomorph.homeomorph_apply _ _ _
  have hQA:NoWanderingDomains.IsQCAnalytic Ja bA:=hAQ
  have hQB:NoWanderingDomains.IsQCAnalytic Jb bB:=hBQ
  have hAi':Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α):=by simpa only[hJa] using hAi
  have hBi':Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β):=by simpa only[hJb] using hBi
  have hHA':∀ᵐ z:ℂ,z∈littleFill (s (0+1)).2.base.left.L→DifferentiableAt ℂ Ja z:=by
    have he:(Ja:ℂ→ℂ)=C.Ca.J:=funext hJa
    simpa only[he] using hHA
  let T':PhysicalTower d hd E a b (s 0).1:=by simpa only[s,Nat.add_zero,E] using T
  obtain ⟨O,Ta,Tb,hTqa,hTqb,hTsa,hTsb⟩:=GeneralMultibrot.FullFiberSpecialized.ActualB13BoundedALOriginWithModelPhysicalTowers.actual_bounded_raw_tail_AL_origin_with_model_physical_towers hd E hE ha hb hCut s hs
    0 C Ja Jb hJa hJb T' hPer' hFillA' hFillB' hBound
  let MA:=actualChooseShiftedModelMarkedSystems O.Ua hE C.Ca.ha O.Sa O.Aa O.nextA
  let MB:=actualChooseShiftedModelMarkedSystems O.Ub hE C.Cb.ha O.Sb O.Ab O.nextB
  have hba:∀k,Ta.q k≤bound:=by
    intro k;rw[hTqa];exact (O.Ua.bound k).2
  have hbb:∀k,Tb.q k≤bound:=by
    intro k;rw[hTqb];exact (O.Ub.bound k).2
  obtain ⟨Xa⟩:=actual_coherent_record_physical_profile O.Ua hE C.Ca.ha Ta hTqa hTsa O.Sa O.Aa O.nextA MA
  obtain ⟨Xb⟩:=actual_coherent_record_physical_profile O.Ub hE C.Cb.ha Tb hTqb hTsb O.Sb O.Ab O.nextB MB
  have hBound₂:2≤bound:=(O.Ua.bound 0).1.trans (O.Ua.bound 0).2
  obtain ⟨B,hB,hWidth⟩:=actual_H4_uniform_balanced_width_cap_direct hd hBound₂ E hE
  have hBa:0<B:=hB
  have hBb:0<B:=hB
  have hWa:=hWidth C.Ca.ha O.Ua Ta hba O.Sa MA Xa
  have hWb:=hWidth C.Cb.ha O.Ub Tb hbb O.Sb MB Xb
  exact GeneralMultibrot.FullFiberSpecialized.ActualB13OriginalRigidityFromALOriginWidths.actual_original_rigidity_from_AL_origin_widths hd E hE ha hb haB hCut s hs 0 C P hAligned
    Ja Jb hJa hJb hQA hQB hα hβ hAi' hBi' hHA' O hBa hBb MA MB
    (by simpa only[actualShiftedModelWidth,actualShiftedModelCentralIndex] using hWa)
    (by simpa only[actualShiftedModelWidth,actualShiftedModelCentralIndex] using hWb)

end GeneralMultibrot.FullFiberSpecialized.ActualH4BalancedRawTailDirectRigidity

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13PairedRawStageExactFill
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRModelStageRealization
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualStageFromPhysicalReturnStrong GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualLittleFillCanonicalEquality GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3800000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_paired_stage_from_both_tracked_exact_fills -/
theorem actual_paired_stage_from_both_tracked_exact_fills {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (L:TrackedReturn d hd a (p*q))(R:TrackedReturn d hd b (p*q))
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (hxK:x∈littleFill L.L)(hyK:y∈littleFill R.L)
    {A B:ℝ}(hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hA':A∈landingAngles d hd b y)(hNe:phaseAngle A≠phaseAngle B)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j):
    ∃W:PhysicalStage d hd E a b p q,
      stageZeroSurvivor W.S a=littleFill L.L∧stageZeroSurvivor W.S b=littleFill R.L∧
      ∃i<p, W.S.x=orbitPoint d a x i∧
        ∃w:ℂ,w=orbitPoint d b y i∧w∈criticalIter d b '' littleFill R.L∧
          W.S.A∈landingAngles d hd b w∧W.S.B∈landingAngles d hd b w∧
          (∀j:ℕ,landingAngles d hd a (orbitPoint d a W.S.x j)=landingAngles d hd b (orbitPoint d b w j)):=by
  obtain ⟨u,S,hLink,hRoot,hCopy,i,hi,hXi,hXK⟩:=
    GeneralMultibrot.FullFiberSpecialized.ActualStageFromPhysicalReturnStrong.actual_paired_satellite_stage_from_physical_return_with_parent_closure hd hq E hE ha hb hCut hx
      L.L L.hU L.hVc L.hVb L.hVf L.hSkip L.h0 hxK hA hB hNe hAP hAM
  have hAway:=actual_stage_root_excluded_repelling_infinite S hb
  have hbW:b∈S.wake:=by
    rcases (S.copy_in_wake_or_root hCopy).2 with h|h
    · exact h
    · exact False.elim (hAway (mem_singleton_iff.1 h))
  obtain ⟨w,hw,hwRep,hwA,hwB,hPortrait,hChar,_,hAvoid⟩:=S.mark hE hb.1 hbW
  have hAi:=phase_lands_iterate hd ha.1 hA i
  have hBi:=phase_lands_iterate hd hb.1 hA' i
  have hL:(d:ℝ)^i*A∈landingAngles d hd a S.x:=hXi.symm ▸ hAi
  have hP0:landingAngles d hd a S.x=landingAngles d hd b w:=by
    simpa only [orbitPoint,iterate_zero,id_eq] using hPortrait 0
  have hL':(d:ℝ)^i*A∈landingAngles d hd b w:=hP0 ▸ hL
  have hW:w=orbitPoint d b y i:=tendsto_nhds_unique hL' hBi
  have hNo:∀j:ℕ,orbitPoint d b w j∉gapSector hd b w S.A S.B:=by
    intro j hj
    have hAng:=phase_lands_iterate hd hb.1 hwA j
    exact disjoint_left.1 (hAvoid j _ hAng) (by
      exact ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩) hj
  have hWk:w∈criticalIter d b '' littleFill R.L:=by
    rw[hW]
    exact actual_global_characteristic_mark_in_little_value_phase hd hb.1 hy S.pos R.L R.hU R.hVb
      R.hVf R.hSkip R.h0 hyK hi (hW ▸ hwA) (hW ▸ hwB) (hW ▸ hChar) (hW ▸ hNo)
  obtain ⟨z,hz,_,hzA,_,_,hAchar,_,_⟩:=S.mark hE ha.1 S.aWake
  have he:z=S.x:=tendsto_nhds_unique hzA S.aLeft
  have hAfix:(criticalIter d a)^[p*q] S.x=S.x:=
    (show IsPeriodicPt (criticalIter d a) p S.x from S.xExact.periodic.2).mul_const q
  have hBfix:(criticalIter d b)^[p*q] w=w:=
    (show IsPeriodicPt (criticalIter d b) p w from hw.periodic.2).mul_const q
  have hAEq:=actual_stage_exact_fill_of_marked_tracked hd E hE S ha S.aInCopy L hXK hAfix S.aLeft S.aRight (he ▸ hAchar)
  have hBEq:=actual_stage_exact_fill_of_marked_tracked hd E hE S hb hCopy R hWk hBfix hwA hwB hChar
  exact ⟨⟨S,u,hLink,hRoot,hCopy⟩,hAEq,hBEq,i,hi,hXi,w,hW,hWk,hwA,hwB,hPortrait⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13PairedRawStageExactFill

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13PairedRawTowerExactFills
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3400000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_paired_physical_stage_of_raw_step_exact_fills -/
theorem actual_paired_physical_stage_of_raw_step_exact_fills {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S T:PairState d hd a b}(hStep:ActualSatelliteStep hd S T):
    ∃q:ℕ,2≤q∧T.1=S.1*q∧
      ∃W:PhysicalStage d hd E a b S.1 q,
        stageZeroSurvivor W.S a=littleFill T.2.base.left.L∧
        stageZeroSurvivor W.S b=littleFill T.2.base.right.L:=by
  rcases S with ⟨p,S⟩
  rcases T with ⟨m,T⟩
  obtain ⟨q,hq,hm,_,_,x,hxK,y,hyK,hx,hy,A,B,hG,hG',hB1,hAP,hAM,_,_,_,_⟩:=hStep
  change m=p*q at hm
  subst m
  obtain ⟨W,hWa,hWb,_⟩:=GeneralMultibrot.FullFiberSpecialized.ActualB13PairedRawStageExactFill.actual_paired_stage_from_both_tracked_exact_fills hd hq E hE ha hb hCut
    T.base.left T.base.right hx hy hxK hyK hG.1 hG.2.1 hG'.1
    (ActualCharacteristicGapWidth.phaseAngle_ne_of_strict_turn hG.2.2.1 hB1) hAP hAM
  exact ⟨q,hq,rfl,W,hWa,hWb⟩

end GeneralMultibrot.FullFiberSpecialized.ActualB13PairedRawTowerExactFills

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13PairedRawTowerExactFills
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3400000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_paired_physical_tower_exact_raw_fills -/
theorem actual_paired_physical_tower_exact_raw_fills {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (s:ℕ→PairState d hd a b)(hSteps:∀i:ℕ,ActualSatelliteStep hd (s i) (s (i+1))):
    ∃T:PhysicalTower d hd E a b (s 0).1,
      (∀i:ℕ,towerPeriod (s 0).1 T.q i=(s i).1)∧
      ∀i:ℕ,stageZeroSurvivor (T.stage i).S a=littleFill (s (i+1)).2.base.left.L∧
        stageZeroSurvivor (T.stage i).S b=littleFill (s (i+1)).2.base.right.L:=by
  classical
  choose q hq hMul W hWa hWb using fun i:ℕ=>
    GeneralMultibrot.FullFiberSpecialized.ActualB13PairedRawTowerExactFills.actual_paired_physical_stage_of_raw_step_exact_fills hd E hE ha hb hCut (hSteps i)
  have hP:∀i:ℕ,towerPeriod (s 0).1 q i=(s i).1:=by
    intro i
    induction i with
    | zero=>rfl
    | succ i ih=>change towerPeriod (s 0).1 q i*q i=(s (i+1)).1
                 rw[ih]
                 exact (hMul i).symm
  let T:PhysicalTower d hd E a b (s 0).1:=⟨q,fun i=>(hP i).symm ▸ W i⟩
  refine ⟨T,hP,fun i=>⟨?_,?_⟩⟩
  · change stageZeroSurvivor (((hP i).symm ▸ W i:PhysicalStage d hd E a b (towerPeriod (s 0).1 q i) (q i)).S) a=_
    rw[actual_paired_stage_cast_survivor]
    exact hWa i
  · change stageZeroSurvivor (((hP i).symm ▸ W i:PhysicalStage d hd E a b (towerPeriod (s 0).1 q i) (q i)).S) b=_
    rw[actual_paired_stage_cast_survivor]
    exact hWb i

end GeneralMultibrot.FullFiberSpecialized.ActualB13PairedRawTowerExactFills

namespace GeneralMultibrot.FullFiberSpecialized.ActualB13MixedTailRetainsPrimitiveWitness
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDensity
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualPrimitiveMixedDeepReturns
open GeneralMultibrot.ActualStrongPairedSatelliteCensus GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3500000

/- Exact original declaration: GeneralMultibrot.ActualNormalizedFilledEnd.actual_marked_mixed_infinite_marked_primitive_or_exact_raw_physical_tower -/
theorem actual_marked_mixed_infinite_marked_primitive_or_exact_raw_physical_tower {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (V:ℕ→MixedState d hd a b)(hNext:∀i:ℕ,MarkedMixedNext (V i) (V (i+1)))
    (hGrowth:∀i:ℕ,2^i≤(V i).1):
    ((∀N:ℕ,∃i≥N,MarkedPhysicalPrimitiveStep (V i) (V (i+1)))∧
      DeepLittleReturns d a∧DeepLittleReturns d b)∨
      ∃N:ℕ,∃T:PhysicalTower d hd E a b (V N).1,
        (∀i,ActualSatelliteStep hd (V (N+i)) (V (N+i+1)))∧
        (∀i,towerPeriod (V N).1 T.q i=(V (N+i)).1)∧
        (∀i,stageZeroSurvivor (T.stage i).S a=littleFill (V (N+i+1)).2.base.left.L)∧
        ∀i,stageZeroSurvivor (T.stage i).S b=littleFill (V (N+i+1)).2.base.right.L:=by
  classical
  by_cases hMany:∀N:ℕ,∃i≥N,MarkedPhysicalPrimitiveStep (V i) (V (i+1))
  · refine Or.inl ⟨hMany,?_⟩
    apply actual_primitive_infinite_mixed_deep_returns hd ha.1 hb.1 V hGrowth
    intro N
    obtain ⟨i,hi,hP⟩:=hMany N
    exact ⟨i,hi,marked_physical_primitive_step_forget hP⟩
  · push_neg at hMany
    obtain ⟨N,hN⟩:=hMany
    let s:ℕ→PairState d hd a b:=fun i=>V (N+i)
    have hStep(i:ℕ):ActualSatelliteStep hd (s i) (s (i+1)):=by
      change ActualSatelliteStep hd (V (N+i)) (V (N+(i+1)))
      rw[show N+(i+1)=N+i+1 by omega]
      exact (hNext (N+i)).2.resolve_left (hN _ (by omega))
    obtain ⟨T,hP,hFill⟩:=GeneralMultibrot.FullFiberSpecialized.ActualB13PairedRawTowerExactFills.actual_paired_physical_tower_exact_raw_fills hd E hE ha hb hCut s hStep
    refine Or.inr ⟨N,T,?_,hP,?_,?_⟩
    · intro i;simpa only[s,Nat.add_assoc] using hStep i
    · intro i
      rw [show N+i+1=N+(i+1) by omega]
      exact (hFill i).1
    · intro i
      rw [show N+i+1=N+(i+1) by omega]
      exact (hFill i).2

end GeneralMultibrot.FullFiberSpecialized.ActualB13MixedTailRetainsPrimitiveWitness

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSSharedNormalizedCharts
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCommonInitialPortrait GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualHybridChildSurvivorCharacterization
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualIntrinsicDividerCharacteristic GeneralMultibrot.ActualHybridIntrinsicDivider
open GeneralMultibrot.ActualLiftSatelliteModelSurvivors GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualPairedSatelliteLift GeneralMultibrot.ActualSuppliedChartCommonCharacteristic
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualRelativeSlitGraph
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRelativeProtectedMarkPiece GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSGlobalHybridChart
open Bornology
open GeneralMultibrot.ActualAKLSSharedNormalizedCharts
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualAKLSSharedNormalizedCharts.actual_shared_global_normalized_charts_exists -/
theorem actual_shared_global_normalized_charts_exists {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (S:StrongPairedReturn d hd a b n):
    ∃C:SharedRelativeCharts S,
      ∃bA bB:NoWanderingDomains.BeltramiCoeff,∃α β:ℂ,
      NoWanderingDomains.IsQCAnalytic C.Ca.J bA∧NoWanderingDomains.IsQCAnalytic C.Cb.J bB∧
      α≠0∧β≠0∧Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α)∧
      Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β):=by
  obtain ⟨Ca,bA,α,hCa,hα,hαInf⟩:=actual_global_normalized_model_chart_exists hd S.base.hn ha S.base.left
  obtain ⟨Cb,bB,β,hCb,hβ,hβInf⟩:=actual_global_normalized_model_chart_exists hd S.base.hn hb S.base.right
  obtain ⟨C,hC1,hC2⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSSharedNormalizedCharts.actual_shared_relative_charts_of_supplied_models hd ha hb hCut S Ca Cb
  exact ⟨C,bA,bB,α,β,hC1.symm ▸ hCa,hC2.symm ▸ hCb,hα,hβ,hC1.symm ▸ hαInf,hC2.symm ▸ hβInf⟩

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSSharedNormalizedCharts

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSIdentityDividingCensus
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDensity
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualSharedRelativeMixedEntryMarked
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualGlobalInitialTracked
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualGlobalMixedCensus
open GeneralMultibrot.ActualPrimitiveMixedDeepReturns GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedPhysicalStageTowerMarked
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualSharedRelativeMixedEntryResidues
open GeneralMultibrot.ActualPrimitivePrefixResidue GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualMarkedMixedDividingCensus GeneralMultibrot.ActualAKLSSharedNormalizedCharts
open GeneralMultibrot.ActualAKLSPeriodOneIdentity
open GeneralMultibrot.ActualAKLSIdentityDividingCensus
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2800000

/- Exact original declaration: GeneralMultibrot.ActualAKLSIdentityDividingCensus.actual_normalized_charts_main_identity -/
theorem actual_normalized_charts_main_identity {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (A:MixedState d hd a b):
    ∃C:SharedRelativeCharts A.2,MainIdentity A C∧
      ∃bA bB:NoWanderingDomains.BeltramiCoeff,∃α β:ℂ,
      NoWanderingDomains.IsQCAnalytic C.Ca.J bA∧NoWanderingDomains.IsQCAnalytic C.Cb.J bB∧
      α≠0∧β≠0∧Tendsto (fun z:ℂ=>C.Ca.J z/z) (Bornology.cobounded ℂ) (𝓝 α)∧
      Tendsto (fun z:ℂ=>C.Cb.J z/z) (Bornology.cobounded ℂ) (𝓝 β):=by
  rcases A with ⟨p,S⟩
  by_cases h:p=1∧littleFill S.base.left.L=filledJuliaSet d a∧littleFill S.base.right.L=filledJuliaSet d b
  · obtain ⟨hp,hA,hB⟩:=h
    subst p
    obtain ⟨C,hCa,hCb,hJA,hJB,bA,bB,hAQ,hBQ,hAi,hBi⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSPeriodOneIdentity.actual_period_one_identity_shared_charts hd ha hb hCut S hA hB
    exact ⟨C,fun _ _ _=>⟨hCa,hCb,hJA,hJB⟩,bA,bB,1,1,hAQ,hBQ,one_ne_zero,one_ne_zero,hAi,hBi⟩
  · obtain ⟨C,bA,bB,α,β,hAQ,hBQ,hα,hβ,hAi,hBi⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSSharedNormalizedCharts.actual_shared_global_normalized_charts_exists hd ha hb hCut S
    exact ⟨C,fun hp hA hB=>False.elim (h ⟨hp,hA,hB⟩),bA,bB,α,β,hAQ,hBQ,hα,hβ,hAi,hBi⟩

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSIdentityDividingCensus

namespace GeneralMultibrot.FullFiberSpecialized.ActualPrimitivePrefixResidue
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualNiceFirstReturnBranches GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualNonreturnValueBranches GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualPrimitivePrefixResidue
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2300000

/- Exact original declaration: GeneralMultibrot.ActualPrimitivePrefixResidue.actual_shared_primitive_residue_physical_cut -/
theorem actual_shared_primitive_residue_physical_cut {d n r:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n}{C:SharedRelativeCharts S}{R R':ℝ}
    (T:PrincipalState C R R')(hr:0<r)(hMin:SharedMinimalReturn T r)(hTrap:SharedTrapped T r):
    ∃X:Set ℂ,X.Finite∧X⊆pulledPhases d (n*(T.1+1)) (actualLandedPhases d hd a C.x)∧
      ∀j:ℕ,¬r∣j → criticalOrbit d a (n*j)∉connectedComponentIn (puzzleRegion hd a X 1) 0:=by
  have hEx:=actual_trapped_primitive_residues_excluded hd hr C.Ca.ha C.hxMod T.2.hR
    T.2.avoidA hMin.1 (fun i hi hir=>(hMin.2.2 i hi hir).1) hTrap.1
  obtain ⟨X,hX,hEq,hIt⟩:=GeneralMultibrot.FullFiberSpecialized.ActualRelativePhysicalPuzzleTransfer.actual_shared_relative_physical_itinerary hd ha hb hCut C (T.1+1)
    (show 0<R/(d:ℝ)^(T.1+1) by have:=T.2.hR;positivity)
  refine ⟨X,hX,?_,?_⟩
  · intro u hu
    rw [hEq] at hu
    obtain ⟨v,hv,hunit,hpow,_⟩:=mem_iUnion₂.1 hu
    exact ⟨hunit,hpow.symm ▸ hv⟩
  · intro j hj h
    have hm:= (hIt 0 j).1 (by simpa only [Nat.mul_zero,criticalOrbit_zero] using h)
    exact hEx j hj (by simpa only [centralPiece,criticalOrbit_zero] using hm)

end GeneralMultibrot.FullFiberSpecialized.ActualPrimitivePrefixResidue

namespace GeneralMultibrot.FullFiberSpecialized.ActualEventualMarkedSurvivorTransfer
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualHybridChildSurvivorCharacterization
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3000000

/- Exact original declaration: GeneralMultibrot.ActualEventualMarkedSurvivorTransfer.actual_common_eventual_cycle_period -/
theorem actual_common_eventual_cycle_period {d m r k p:ℕ} (hd:2≤d) (hr:0<r)
    {a b z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hu:u∈eventualPhaseSet d m r) (hm:m≤k)
    (hz:ExactPeriodicPoint d a (orbitPoint d a z k) p)
    (hza:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwb:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w)) :
    ExactPeriodicPoint d b (orbitPoint d b w k) p:=by
  have hV:u^(d^k)∈eventualPhaseSet d 0 r:=by
    refine ⟨by simp [norm_pow,hu.1],?_⟩
    have e:=eventualPhaseSet_of_early_periodicity (d:=d) (m:=k) (j:=m) hm hu.1 hu.2
    simpa using e.2
  exact GeneralMultibrot.FullFiberSpecialized.ActualPeriodicLandingSurvivorTransfer.actual_common_periodic_landing_exact_period hd hr ha hb hCut hV
    (image_ray_lands hd (globalChart d hd) ha.1 hu.1 k hza)
    (image_ray_lands hd (globalChart d hd) hb.1 hu.1 k hwb) hz

end GeneralMultibrot.FullFiberSpecialized.ActualEventualMarkedSurvivorTransfer

namespace GeneralMultibrot.FullFiberSpecialized.ActualCommonMarkedSectorTransfer
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualPuzzleHeightIndependence
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.ActualMarkedEndpointPuzzleItinerary GeneralMultibrot.ActualFiniteCutCriticalItinerary
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.RayPullbackLanding GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2900000

/- Exact original declaration: GeneralMultibrot.ActualCommonMarkedSectorTransfer.actual_shared_ray_pair_marked_endpoint_side -/
theorem actual_shared_ray_pair_marked_endpoint_side {d m n:ℕ} (hd:2≤d) (hn:0<n)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d m n) (hB:phaseAngle B∈eventualPhaseSet d m n)
    {v:ℂ} (hv:v∈eventualPhaseSet d m n)
    (hvA:¬ActualColand d hd a (phaseAngle A) v) (hvB:¬ActualColand d hd a (phaseAngle B) v):
    landingPoint (fun p=>globalChi d hd p.1 p.2) a v∈gapSector hd a x A B↔
      landingPoint (fun p=>globalChi d hd p.1 p.2) b v∈gapSector hd b y A B:=by
  let u:=pairPhases A B
  let s:=phaseAngle ((A+B)/2)
  have hI:Injective u:=pairPhases_injective (phaseAngle_ne_of_strict_turn hAB hB1)
  have hu(i:Fin 2):u i∈eventualPhaseSet d m n:=by
    rcases fin_two_cases i with rfl|rfl
    · simpa [u,pairPhases] using hA
    · simpa [u,pairPhases] using hB
  have hSu(i:Fin 2):s≠u i:=by
    rcases fin_two_cases i with rfl|rfl
    · exact (phaseAngle_ne_of_strict_turn (by linarith:A<(A+B)/2) (by linarith:(A+B)/2<A+1)).symm
    · exact phaseAngle_ne_of_strict_turn (by linarith:(A+B)/2<B) (by linarith:B<(A+B)/2+1)
  have hAvoid(i:Fin 2):¬ActualColand d hd a (u i) v:=by
    rcases fin_two_cases i with rfl|rfl
    · simpa [u,pairPhases] using hvA
    · simpa [u,pairPhases] using hvB
  have h:=GeneralMultibrot.FullFiberSpecialized.ActualMarkedEndpointPuzzleItinerary.actual_marked_endpoint_piece_position_of_indistinguishable hd hn hu hI (norm_phaseAngle _) hv hSu ha hb hCut hAvoid
  have heA:=actual_two_ray_canonical_piece_eq_sector hd ha.1 hAB hB1 hAa hBa
  have heB:=actual_two_ray_canonical_piece_eq_sector hd hb.1 hAB hB1 hAb hBb
  change landingPoint (fun p=>globalChi d hd p.1 p.2) a v∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) (pairPhases A B) (phaseAngle ((A+B)/2)) a↔
    landingPoint (fun p=>globalChi d hd p.1 p.2) b v∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) (pairPhases A B) (phaseAngle ((A+B)/2)) b at h
  rw [heA,heB] at h
  have haK:=actual_eventual_landingPoint_in_filled hd hn ha.1 hv
  have hbK:=actual_eventual_landingPoint_in_filled hd hn hb.1 hv
  exact ⟨fun haS=>(h.1 ⟨haS,by change greenPotential d a (landingPoint _ a v)<1;rw [greenPotential_zero_of_mem_filled hd haK];norm_num⟩).1,
    fun hbS=>(h.2 ⟨hbS,by change greenPotential d b (landingPoint _ b v)<1;rw [greenPotential_zero_of_mem_filled hd hbK];norm_num⟩).1⟩

end GeneralMultibrot.FullFiberSpecialized.ActualCommonMarkedSectorTransfer

namespace GeneralMultibrot.FullFiberSpecialized.ActualEventualPreimageCutSide
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualFiniteCutRationalLamination GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualFiniteCutPeriodicLamination
open GeneralMultibrot.ActualEventualPreimageCutSide
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3000000

/- Exact original declaration: GeneralMultibrot.ActualEventualPreimageCutSide.actual_protected_eventual_mark_preimage_side -/
theorem actual_protected_eventual_mark_preimage_side {d m r h s i p j q:ℕ} (hd:2≤d)
    (hr:0<r) (hs:0<s)
    {a b z w x y u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hu:u∈eventualPhaseSet d m r)
    (hz:ExactPeriodicPoint d a (orbitPoint d a z i) p)
    (hx:ExactPeriodicPoint d a (orbitPoint d a x j) q) (hne:p≠q)
    (hza:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwb:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w))
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d h s) (hB:phaseAngle B∈eventualPhaseSet d h s)
    (k:ℕ):
    orbitPoint d a z k∈gapSector hd a x A B↔orbitPoint d b w k∈gapSector hd b y A B:=by
  let N:=r*s
  let M:=max m h
  let v:=u^(d^k)
  have hN:0<N:=Nat.mul_pos hr hs
  have huE:u∈eventualPhaseSet d M N:=by
    have e:=eventualPhaseSet_period_mul hu s
    exact eventualPhaseSet_of_early_periodicity (le_max_left _ _) e.1 e.2
  have hv:v∈eventualPhaseSet d M N:=eventualPhaseSet_pow_forward huE k
  have hLift(t:ℂ)(ht:t∈eventualPhaseSet d h s):t∈eventualPhaseSet d M N:=by
    have e:t∈eventualPhaseSet d h N:=by dsimp [N];rw [Nat.mul_comm];exact eventualPhaseSet_period_mul ht r
    exact eventualPhaseSet_of_early_periodicity (le_max_right _ _) e.1 e.2
  have hvA:=image_ray_lands hd (globalChart d hd) ha.1 hu.1 k hza
  have hvB:=image_ray_lands hd (globalChart d hd) hb.1 hu.1 k hwb
  have hAvoid:orbitPoint d a z k≠x:=by
    simpa [orbitPoint] using actual_distinct_eventual_cycles_disjoint hz hx hne k 0
  have hNA:¬ActualColand d hd a (phaseAngle A) v:=by
    rintro ⟨w',h1,h2⟩
    exact hAvoid ((tendsto_nhds_unique hvA h2).trans (tendsto_nhds_unique h1 hAa))
  have hNB:¬ActualColand d hd a (phaseAngle B) v:=by
    rintro ⟨w',h1,h2⟩
    exact hAvoid ((tendsto_nhds_unique hvA h2).trans (tendsto_nhds_unique h1 hBa))
  have he:=GeneralMultibrot.FullFiberSpecialized.ActualCommonMarkedSectorTransfer.actual_shared_ray_pair_marked_endpoint_side hd hN ha hb hCut hAB hB1 hAa hBa hAb hBb
    (hLift _ hA) (hLift _ hB) hv hNA hNB
  rwa [landingPoint_eq hvA,landingPoint_eq hvB] at he

end GeneralMultibrot.FullFiberSpecialized.ActualEventualPreimageCutSide

namespace GeneralMultibrot.FullFiberSpecialized.ActualRelativeProtectedMarkPiece
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualCompactRayGraphPairCriterion
open GeneralMultibrot.ActualCompactPairSide GeneralMultibrot.ActualIntrinsicSameSide
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCommonRayPairOrbitTransfer
open GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualPairedRelativePuzzleComponents GeneralMultibrot.ActualEventualPreimageCutSide
open GeneralMultibrot.ActualRelativeSlitGraph GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualRelativeProtectedMarkPiece
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualRelativeProtectedMarkPiece.actual_relative_protected_mark_pair_components -/
theorem actual_relative_protected_mark_pair_components {d n q m h r k p:ℕ} (hd:2≤d) (hq:0<q) (hr:0<r)
    {a b x y z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n} {Ca:ModelChart S.base.left} {Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m)
    (hPer:∀u∈actualLandedPhases d hd a x,u^(d^(n*q))=u)
    (hx:ExactPeriodicPoint d a x n)
    (hu:u∈eventualPhaseSet d h r) (hzP:ExactPeriodicPoint d a (orbitPoint d a z k) p) (hnp:n<p)
    (hz:z∈littleFill S.base.left.L) (hw:w∈littleFill S.base.right.L)
    (hzL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w))
    {i j:M.X} (hij:i≠j) (hStar:M.za i=M.za j):
    Ca.J z∈connectedComponentIn (pairCompact hd Ca.a (M.qa i) (M.qa j) (Ca.J (M.za i)))ᶜ 0↔
    Cb.J w∈connectedComponentIn (pairCompact hd Cb.a (M.qb i) (M.qb j) (Cb.J (M.zb i)))ᶜ 0:=by
  have hStarB: M.zb i=M.zb j:=(M.stars i j).1 hStar
  have hU(i:M.X):(i:ℂ)∈eventualPhaseSet d (n*m) (n*q):=by
    have he:(i:ℂ)∈physicalFullPulledPhases S.base.left m x:=M.Xleft ▸ i.2
    obtain ⟨u,hu,hwN,hwP,_⟩:=mem_iUnion₂.1 he
    exact ⟨hwN,by rw [hwP,hPer u hu]⟩
  obtain ⟨A,B,hAB,hB1,hAi,hBj⟩:=distinct_phases_ordered_angles (M.unit i) (M.unit j)
    (fun he=>hij (Subtype.ext he))
  obtain ⟨P,Q,hPQ,hQ1,hPi,hQj⟩:=distinct_phases_ordered_angles (M.qaUnit i) (M.qaUnit j)
    (fun he=>hij (M.qaInj he))
  obtain ⟨P',Q',hPQ',hQ1',hPi',hQj'⟩:=distinct_phases_ordered_angles (M.qbUnit i) (M.qbUnit j)
    (fun he=>hij (M.qbInj he))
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
  have hP:P∈landingAngles d hd Ca.a (Ca.J (M.za i)):=by
    change Tendsto (rayPt _ Ca.a (phaseAngle P)) _ _
    rw [hPi];exact M.qaLand i
  have hQ:Q∈landingAngles d hd Ca.a (Ca.J (M.za i)):=by
    change Tendsto (rayPt _ Ca.a (phaseAngle Q)) _ _
    rw [hQj,hStar];exact M.qaLand j
  have hP':P'∈landingAngles d hd Cb.a (Cb.J (M.zb i)):=by
    change Tendsto (rayPt _ Cb.a (phaseAngle P')) _ _
    rw [hPi'];exact M.qbLand i
  have hQ':Q'∈landingAngles d hd Cb.a (Cb.J (M.zb i)):=by
    change Tendsto (rayPt _ Cb.a (phaseAngle Q')) _ _
    rw [hQj',hStarB];exact M.qbLand j
  have hAP:Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (physicalStrip hd a (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle P)):=by
    simp only [physicalStrip_eq_angle_ray,hAi,hPi];exact M.qaLim i
  have hBQ:Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (physicalStrip hd a (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle Q)):=by
    simp only [physicalStrip_eq_angle_ray,hBj,hQj];exact M.qaLim j
  have hAP':Tendsto (fun t=>globalPhi d hd Cb.a (Cb.J (physicalStrip hd b (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle P')):=by
    simp only [physicalStrip_eq_angle_ray,hAi,hPi'];exact M.qbLim i
  have hBQ':Tendsto (fun t=>globalPhi d hd Cb.a (Cb.J (physicalStrip hd b (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle Q')):=by
    simp only [physicalStrip_eq_angle_ray,hBj,hQj'];exact M.qbLim j

  have hXa:ExactPeriodicPoint d a (orbitPoint d a (M.za i) (n*m)) n:=by
    have he:orbitPoint d a (M.za i) (n*m)=x:=by rw [orbitPoint,iterate_mul];exact M.zaRet i
    rwa [he]
  have hzNe:z≠M.za i:=by simpa [orbitPoint] using actual_distinct_eventual_cycles_disjoint hzP hXa hnp.ne' 0 0
  have hwNe:w≠M.zb i:=by
    intro he
    have hW:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 (M.zb i)):=he ▸ hwL
    let N:=r*(n*q)
    let H:=max h (n*m)
    have hN:0<N:=Nat.mul_pos hr (Nat.mul_pos S.base.hn hq)
    have huE:u∈eventualPhaseSet d H N:=by
      have e:=eventualPhaseSet_period_mul hu (n*q)
      exact eventualPhaseSet_of_early_periodicity (le_max_left _ _) e.1 e.2
    have hiE:(i:ℂ)∈eventualPhaseSet d H N:=by
      have e:(i:ℂ)∈eventualPhaseSet d (n*m) N:=by
        dsimp [N];rw [Nat.mul_comm r (n*q)];exact eventualPhaseSet_period_mul (hU i) r
      exact eventualPhaseSet_of_early_periodicity (le_max_right _ _) e.1 e.2
    obtain ⟨z',h1,h2⟩:=(GeneralMultibrot.FullFiberSpecialized.ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd hN huE hiE ha hb hCut).2
      ⟨M.zb i,hW,M.zbLand i⟩
    exact hzNe ((tendsto_nhds_unique hzL h1).trans (tendsto_nhds_unique h2 (M.zaLand i)))
  have h0NeA:(0:ℂ)≠M.za i:=by simpa only [criticalOrbit_zero] using M.awayA i 0
  have h0NeB:(0:ℂ)≠M.zb i:=by simpa only [criticalOrbit_zero] using M.awayB i 0
  have hAmodel:=actual_intrinsic_same_side_iff hd S.base.hn ha S.base.left Ca (M.zaK i) S.base.left.h0 hz
    h0NeA hzNe hAB hB1 hPQ hQ1 hA hB hP hQ hAP hBQ
  have hBmodel:=actual_intrinsic_same_side_iff hd S.base.hn hb S.base.right Cb (M.zbK i) S.base.right.h0 hw
    h0NeB hwNe hAB hB1 hPQ' hQ1' hA' hB' hP' hQ' hAP' hBQ'
  rw [Ca.J0] at hAmodel
  rw [Cb.J0] at hBmodel
  have hAphase:phaseAngle A∈eventualPhaseSet d (n*m) (n*q):=hAi.symm ▸ hU i
  have hBphase:phaseAngle B∈eventualPhaseSet d (n*m) (n*q):=hBj.symm ▸ hU j
  have hSide0:(0:ℂ)∈gapSector hd a (M.za i) A B↔(0:ℂ)∈gapSector hd b (M.zb i) A B:=by
    simpa only [criticalOrbit_zero] using GeneralMultibrot.FullFiberSpecialized.ActualCommonRayPairOrbitTransfer.actual_shared_ray_pair_criticalOrbit_side hd (Nat.mul_pos S.base.hn hq)
      ha hb hCut hAB hB1 hA hB hA' hB' hAphase hBphase 0
  have hSideZ:z∈gapSector hd a (M.za i) A B↔w∈gapSector hd b (M.zb i) A B:=by
    simpa [orbitPoint] using GeneralMultibrot.FullFiberSpecialized.ActualEventualPreimageCutSide.actual_protected_eventual_mark_preimage_side hd hr (Nat.mul_pos S.base.hn hq)
      ha hb hCut hu hzP hXa hnp.ne' hzL hwL hAB hB1 hA hB hA' hB' hAphase hBphase 0
  have hKa:littleFill S.base.left.L⊆S.base.left.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
  have hKb:littleFill S.base.right.L⊆S.base.right.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.right.L.closureIn)
  have hJ0a:(0:ℂ)≠Ca.J (M.za i):=by
    rw [←Ca.J0];intro he
    exact h0NeA (Ca.Ji (hKa S.base.left.h0) (hKa (M.zaK i)) he)
  have hJ0b:(0:ℂ)≠Cb.J (M.zb i):=by
    rw [←Cb.J0];intro he
    exact h0NeB (Cb.Ji (hKb S.base.right.h0) (hKb (M.zbK i)) he)
  have hJza:Ca.J z≠Ca.J (M.za i):=fun he=>hzNe (Ca.Ji (hKa hz) (hKa (M.zaK i)) he)
  have hJwb:Cb.J w≠Cb.J (M.zb i):=fun he=>hwNe (Cb.Ji (hKb hw) (hKb (M.zbK i)) he)
  have hLeft:=actual_compact_pair_same_side_iff hd Ca.ha.1 hPQ hQ1 hP hQ
    (by simpa only [Ca.J0] using (Ca.Img ▸ mem_image_of_mem Ca.J S.base.left.h0 : Ca.J 0∈filledJuliaSet d Ca.a))
    (show Ca.J z∈filledJuliaSet d Ca.a from Ca.Img ▸ mem_image_of_mem Ca.J hz) hJ0a hJza
  have hRight:=actual_compact_pair_same_side_iff hd Cb.ha.1 hPQ' hQ1' hP' hQ'
    (by simpa only [Cb.J0] using (Cb.Img ▸ mem_image_of_mem Cb.J S.base.right.h0 : Cb.J 0∈filledJuliaSet d Cb.a))
    (show Cb.J w∈filledJuliaSet d Cb.a from Cb.Img ▸ mem_image_of_mem Cb.J hw) hJ0b hJwb
  rw [hPi,hQj] at hLeft
  rw [hPi',hQj'] at hRight
  exact hLeft.trans (hAmodel.symm.trans ((by rw [hSide0,hSideZ] :
    ((0:ℂ)∈gapSector hd a (M.za i) A B↔z∈gapSector hd a (M.za i) A B)↔
    ((0:ℂ)∈gapSector hd b (M.zb i) A B↔w∈gapSector hd b (M.zb i) A B)).trans
      (hBmodel.trans hRight.symm)))

end GeneralMultibrot.FullFiberSpecialized.ActualRelativeProtectedMarkPiece

namespace GeneralMultibrot.FullFiberSpecialized.ActualRelativeProtectedMarkPiece
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualCompactRayGraphPairCriterion
open GeneralMultibrot.ActualCompactPairSide GeneralMultibrot.ActualIntrinsicSameSide
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCommonRayPairOrbitTransfer
open GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualPairedRelativePuzzleComponents GeneralMultibrot.ActualEventualPreimageCutSide
open GeneralMultibrot.ActualRelativeSlitGraph GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualRelativeProtectedMarkPiece
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualRelativeProtectedMarkPiece.actual_protected_mark_relative_graph_membership -/
theorem actual_protected_mark_relative_graph_membership {d n q m h r k p:ℕ} (hd:2≤d) (hq:0<q) (hr:0<r)
    {a b x y z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n} {Ca:ModelChart S.base.left} {Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m) (hX:M.X.Nonempty)
    (hPer:∀u∈actualLandedPhases d hd a x,u^(d^(n*q))=u)
    (hx:ExactPeriodicPoint d a x n)
    (hu:u∈eventualPhaseSet d h r) (hzP:ExactPeriodicPoint d a (orbitPoint d a z k) p) (hnp:n<p)
    (hz:z∈littleFill S.base.left.L) (hw:w∈littleFill S.base.right.L)
    (hzL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w)):
    Ca.J z∈connectedComponentIn (finiteCompactGraph hd Ca.a M.qa (Ca.J∘M.za))ᶜ 0↔
    Cb.J w∈connectedComponentIn (finiteCompactGraph hd Cb.a M.qb (Cb.J∘M.zb))ᶜ 0:=by
  classical
  haveI:Fintype M.X:=M.Fin.fintype
  let chooseAt(p:ℂ):M.X:=if h:∃i:M.X,M.za i=p then Classical.choose h else ⟨Classical.choose hX,Classical.choose_spec hX⟩
  let base(i:M.X):M.X:=chooseAt (M.za i)
  have hBase(i:M.X):M.za (base i)=M.za i:=by
    have h:∃j:M.X,M.za j=M.za i:=⟨i,rfl⟩
    simp only [base,chooseAt,dif_pos h]
    exact Classical.choose_spec h
  have hEq(i j:M.X)(h:M.za i=M.za j):base i=base j:=congrArg chooseAt h
  let s:Finset M.X:=Finset.univ.filter (fun i=>i≠base i)
  have hCover(i:M.X):i∈s∨∃j∈s,base j=i:=by
    by_cases he:i=base i
    · obtain ⟨j,hji,hj⟩:=M.two i
      have hB:base j=i:=(hEq j i hj).trans he.symm
      have hjs:j∈s:=by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,hB];exact hji
      exact Or.inr ⟨j,hjs,hB⟩
    · exact Or.inl (by simp [s,he])
  have hs:s.Nonempty:=by
    obtain ⟨u,hu⟩:=hX
    rcases hCover ⟨u,hu⟩ with h|⟨j,hj,_⟩
    · exact ⟨_,h⟩
    · exact ⟨j,hj⟩
  have hBaseB(i:M.X):M.zb (base i)=M.zb i:=(M.stars (base i) i).1 (hBase i)
  have hSubA:littleFill S.base.left.L⊆S.base.left.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
  have hSubB:littleFill S.base.right.L⊆S.base.right.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.right.L.closureIn)
  have hGA:=actual_compact_graph_same_component_iff hd Ca.ha.1 M.qa (Ca.J∘M.za) M.qaUnit M.qaInj M.qaLand
    base (fun i=>congrArg Ca.J (hBase i))
    (fun i j h=>hEq i j (Ca.Ji (hSubA (M.zaK i)) (hSubA (M.zaK j)) h)) s hs hCover
    (a:=0) (b:=Ca.J z)
  have hGB:=actual_compact_graph_same_component_iff hd Cb.ha.1 M.qb (Cb.J∘M.zb) M.qbUnit M.qbInj M.qbLand
    base (fun i=>congrArg Cb.J (hBaseB i))
    (fun i j h=>hEq i j ((M.stars i j).2 (Cb.Ji (hSubB (M.zbK i)) (hSubB (M.zbK j)) h))) s hs hCover
    (a:=0) (b:=Cb.J w)
  rw [hGA,hGB]
  constructor
  · intro hy i hi
    have hNe:i≠base i:=(Finset.mem_filter.1 hi).2
    exact (GeneralMultibrot.FullFiberSpecialized.ActualRelativeProtectedMarkPiece.actual_relative_protected_mark_pair_components hd hq hr ha hb hCut M hPer hx hu hzP hnp hz hw hzL hwL
      hNe (hBase i).symm).1 (hy i hi)
  · intro hy i hi
    have hNe:i≠base i:=(Finset.mem_filter.1 hi).2
    exact (GeneralMultibrot.FullFiberSpecialized.ActualRelativeProtectedMarkPiece.actual_relative_protected_mark_pair_components hd hq hr ha hb hCut M hPer hx hu hzP hnp hz hw hzL hwL
      hNe (hBase i).symm).2 (hy i hi)

end GeneralMultibrot.FullFiberSpecialized.ActualRelativeProtectedMarkPiece

namespace GeneralMultibrot.FullFiberSpecialized.ActualRelativeProtectedMarkPiece
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualCompactRayGraphPairCriterion
open GeneralMultibrot.ActualCompactPairSide GeneralMultibrot.ActualIntrinsicSameSide
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCommonRayPairOrbitTransfer
open GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualPairedRelativePuzzleComponents GeneralMultibrot.ActualEventualPreimageCutSide
open GeneralMultibrot.ActualRelativeSlitGraph GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualRelativeProtectedMarkPiece
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualRelativeProtectedMarkPiece.actual_protected_mark_relative_piece_membership -/
theorem actual_protected_mark_relative_piece_membership {d n q m h r k p:ℕ} (hd:2≤d) (hq:0<q) (hr:0<r)
    {a b x y z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n} {Ca:ModelChart S.base.left} {Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m) (hX:M.X.Nonempty)
    (hPer:∀u∈actualLandedPhases d hd a x,u^(d^(n*q))=u)
    (hx:ExactPeriodicPoint d a x n)
    (hu:u∈eventualPhaseSet d h r) (hzP:ExactPeriodicPoint d a (orbitPoint d a z k) p) (hnp:n<p)
    (hz:z∈littleFill S.base.left.L) (hw:w∈littleFill S.base.right.L)
    (hzL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w))
    {R R':ℝ} (hR:0<R) (hR':0<R'):
    Ca.J z∈connectedComponentIn (puzzleRegion hd Ca.a (pulledPhases d m (actualLandedPhases d hd Ca.a (Ca.J x))) R) 0↔
    Cb.J w∈connectedComponentIn (puzzleRegion hd Cb.a (pulledPhases d m (actualLandedPhases d hd Cb.a (Cb.J y))) R') 0:=by
  classical
  haveI:Fintype M.X:=M.Fin.fintype
  have hKa:littleFill S.base.left.L⊆S.base.left.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
  have hKb:littleFill S.base.right.L⊆S.base.right.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.right.L.closureIn)
  have h0A:(0:ℂ)∈filledJuliaSet d Ca.a:=by
    have h:Ca.J 0∈filledJuliaSet d Ca.a:=Ca.Img ▸ mem_image_of_mem _ S.base.left.h0
    simpa only [Ca.J0] using h
  have h0B:(0:ℂ)∈filledJuliaSet d Cb.a:=by
    have h:Cb.J 0∈filledJuliaSet d Cb.a:=Cb.Img ▸ mem_image_of_mem _ S.base.right.h0
    simpa only [Cb.J0] using h
  have h0NeA(i:M.X):(0:ℂ)≠Ca.J (M.za i):=by
    rw [←Ca.J0]
    intro he
    exact M.awayA i 0 (by simpa only [criticalOrbit_zero] using Ca.Ji (hKa S.base.left.h0) (hKa (M.zaK i)) he)
  have h0NeB(i:M.X):(0:ℂ)≠Cb.J (M.zb i):=by
    rw [←Cb.J0]
    intro he
    exact M.awayB i 0 (by simpa only [criticalOrbit_zero] using Cb.Ji (hKb S.base.right.h0) (hKb (M.zbK i)) he)
  have hAeq:=actual_compact_graph_component_eq_slit hd Ca.ha.1 M.qa (Ca.J∘M.za) M.qaUnit M.qaLand h0A h0NeA
  have hBeq:=actual_compact_graph_component_eq_slit hd Cb.ha.1 M.qb (Cb.J∘M.zb) M.qbUnit M.qbLand h0B h0NeB
  have hComp:=GeneralMultibrot.FullFiberSpecialized.ActualRelativeProtectedMarkPiece.actual_protected_mark_relative_graph_membership hd hq hr ha hb hCut M hX hPer hx hu hzP hnp hz hw hzL hwL
  rw [hAeq,hBeq] at hComp
  have hFinA:(range M.qa).Finite:=finite_range _
  have hFinB:(range M.qb).Finite:=finite_range _
  have hUnitA(t:ℂ)(ht:t∈range M.qa):‖t‖=1:=by obtain ⟨i,rfl⟩:=ht;exact M.qaUnit i
  have hUnitB(t:ℂ)(ht:t∈range M.qb):‖t‖=1:=by obtain ⟨i,rfl⟩:=ht;exact M.qbUnit i
  have hRayA(t:ℂ)(ht:t∈range M.qa):∃e:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) Ca.a t) (𝓝[>] 0) (𝓝 e):=by
    obtain ⟨i,rfl⟩:=ht;exact ⟨_,M.qaLand i⟩
  have hRayB(t:ℂ)(ht:t∈range M.qb):∃e:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) Cb.a t) (𝓝[>] 0) (𝓝 e):=by
    obtain ⟨i,rfl⟩:=ht;exact ⟨_,M.qbLand i⟩
  have hzaK:Ca.J z∈filledJuliaSet d Ca.a:=Ca.Img ▸ mem_image_of_mem _ hz
  have hwbK:Cb.J w∈filledJuliaSet d Cb.a:=Cb.Img ▸ mem_image_of_mem _ hw
  rw [←M.qaRange,←M.qbRange]
  exact (actual_puzzle_phase_family_any_height hd Ca.ha.1 hFinA hUnitA hRayA h0A hzaK hR one_pos).trans
    (hComp.trans (actual_puzzle_phase_family_any_height hd Cb.ha.1 hFinB hUnitB hRayB h0B hwbK one_pos hR'))

end GeneralMultibrot.FullFiberSpecialized.ActualRelativeProtectedMarkPiece

namespace GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeChartSelection
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCommonInitialPortrait GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualHybridChildSurvivorCharacterization
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualIntrinsicDividerCharacteristic GeneralMultibrot.ActualHybridIntrinsicDivider
open GeneralMultibrot.ActualLiftSatelliteModelSurvivors GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualPairedSatelliteLift GeneralMultibrot.ActualSuppliedChartCommonCharacteristic
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualRelativeSlitGraph
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRelativeProtectedMarkPiece GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualSharedRelativeChartSelection.actual_shared_relative_chart_protected_mark -/
theorem actual_shared_relative_chart_protected_mark {d n h r k p:ℕ} (hd:2≤d) (hr:0<r)
    {a b z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts S)
    (hu:u∈eventualPhaseSet d h r) (hzP:ExactPeriodicPoint d a (orbitPoint d a z k) p) (hnp:n<p)
    (hz:z∈littleFill S.base.left.L) (hw:w∈littleFill S.base.right.L)
    (hzL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w))
    (m:ℕ) {R R':ℝ} (hR:0<R) (hR':0<R'):
    C.Ca.J z∈connectedComponentIn (puzzleRegion hd C.Ca.a (pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))) R) 0↔
    C.Cb.J w∈connectedComponentIn (puzzleRegion hd C.Cb.a (pulledPhases d m (actualLandedPhases d hd C.Cb.a (C.Cb.J C.y))) R') 0:=by
  obtain ⟨M,hM⟩:=GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeChartSelection.actual_shared_relative_puzzle_marking hd ha hb hCut C m
  exact GeneralMultibrot.FullFiberSpecialized.ActualRelativeProtectedMarkPiece.actual_protected_mark_relative_piece_membership hd (by have := C.hq;omega:0<C.q) hr
    ha hb hCut M hM C.hPer C.hxP hu hzP hnp hz hw hzL hwL hR hR'

end GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeChartSelection

namespace GeneralMultibrot.FullFiberSpecialized.ActualPairedPrimitiveLift
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPairedPrimitiveNest
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualEventualPreimageCutSide
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPairedPrimitiveLift
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualPairedPrimitiveLift.actual_primitive_model_survivor_membership -/
theorem actual_primitive_model_survivor_membership {d n s m h r k p:ℕ} (hd:2≤d) (hr:0 < r)
    {a b z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts S)
    (Na:LittleReturn d C.Ca.a s) (Nb:LittleReturn d C.Cb.a s)
    {R R':ℝ} (hR:0 < R) (hR':0 < R')
    (hUa:Na.U=centralPiece hd C.Ca.a (C.Ca.J C.x) R m)
    (hUb:Nb.U=centralPiece hd C.Cb.a (C.Cb.J C.y) R' m)
    (hu:u∈eventualPhaseSet d h r) (hzP:ExactPeriodicPoint d a (orbitPoint d a z k) p) (hnp:n < p)
    (hz:z∈littleFill S.base.left.L) (hw:w∈littleFill S.base.right.L)
    (hzL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w)):
    C.Ca.J z∈littleFill Na↔C.Cb.J w∈littleFill Nb:=by
  have equiv(j:ℕ):
      ((criticalIter d C.Ca.a)^[s])^[j] (C.Ca.J z)∈Na.U↔
      ((criticalIter d C.Cb.a)^[s])^[j] (C.Cb.J w)∈Nb.U:=by
    let l:=n*(s*j)
    let za:=orbitPoint d a z l
    let wb:=orbitPoint d b w l
    have hK(ξ:ℂ)(v:ℂ)(L:LittleReturn d ξ n)(hv:v∈littleFill L)(i:ℕ):
        ((criticalIter d ξ)^[n])^[i] v∈littleFill L:=by
      induction i with
      | zero=>exact hv
      | succ i ih=>rw [iterate_succ_apply'];exact littleFill_return_invariant L ih
    have hzaK:za∈littleFill S.base.left.L:=by
      dsimp [za,l,orbitPoint];rw [iterate_mul]
      exact hK a z S.base.left.L hz (s*j)
    have hwbK:wb∈littleFill S.base.right.L:=by
      dsimp [wb,l,orbitPoint];rw [iterate_mul]
      exact hK b w S.base.right.L hw (s*j)
    have hzaP:ExactPeriodicPoint d a (orbitPoint d a za k) p:=by
      dsimp [za];rw [←orbitPoint_add]
      exact exact_eventual_period_later hzP (Nat.le_add_right _ _)
    have hzaL:=image_ray_lands hd (globalChart d hd) ha.1 hu.1 l hzL
    have hwbL:=image_ray_lands hd (globalChart d hd) hb.1 hu.1 l hwL
    have haJ:C.Ca.J za=((criticalIter d C.Ca.a)^[s])^[j] (C.Ca.J z):=by
      dsimp [za,l,orbitPoint]
      simpa only [←iterate_mul] using actual_old_fill_iterate_conjugacy C.Ca hz (s*j)
    have hbJ:C.Cb.J wb=((criticalIter d C.Cb.a)^[s])^[j] (C.Cb.J w):=by
      dsimp [wb,l,orbitPoint]
      simpa only [←iterate_mul] using actual_old_fill_iterate_conjugacy C.Cb hw (s*j)
    have e:=GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeChartSelection.actual_shared_relative_chart_protected_mark hd hr ha hb hCut C
      (eventualPhaseSet_pow_forward hu l) hzaP hnp hzaK hwbK hzaL hwbL m
        (show 0 < R/(d:ℝ)^m by positivity) (show 0 < R'/(d:ℝ)^m by positivity)
    rw [←haJ,←hbJ,hUa,hUb]
    exact e
  change (∀j:ℕ,((criticalIter d C.Ca.a)^[s])^[j] (C.Ca.J z)∈Na.U)↔
    (∀j:ℕ,((criticalIter d C.Cb.a)^[s])^[j] (C.Cb.J w)∈Nb.U)
  exact ⟨fun h j=>(equiv j).1 (h j),fun h j=>(equiv j).2 (h j)⟩

end GeneralMultibrot.FullFiberSpecialized.ActualPairedPrimitiveLift

namespace GeneralMultibrot.FullFiberSpecialized.ActualPairedPrimitiveLiftWithEndpointClosure
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPairedPrimitiveNest
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualEventualPreimageCutSide
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPairedPrimitiveLift
open GeneralMultibrot.ActualPeriodicLandingClosureInvariant
open GeneralMultibrot.ActualPrimitiveStepPeriodicEndpoint
open GeneralMultibrot.ActualPairedPrimitiveLiftWithEndpointClosure
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualPairedPrimitiveLiftWithEndpointClosure.actual_paired_trapped_primitive_lift_with_endpoint_closure -/
theorem actual_paired_trapped_primitive_lift_with_endpoint_closure {d n D s:ℕ} (hd:2≤d) (hs:2≤s)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts S)
    {R R':ℝ} (hR:0 < R) (hR':0 < R')
    (hShieldA:Disjoint (closure (centralPiece hd C.Ca.a (C.Ca.J C.x) R (D+1)))
      (completeRaySet hd C.Ca.a (pulledPhases d D (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)))))
    (hShieldB:Disjoint (closure (centralPiece hd C.Cb.a (C.Cb.J C.y) R' (D+1)))
      (completeRaySet hd C.Cb.a (pulledPhases d D (actualLandedPhases d hd C.Cb.a (C.Cb.J C.y)))))
    (hRet:criticalOrbit d C.Ca.a s∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (D+1))
    (hFirst:∀i:ℕ,0 < i→i < s→criticalOrbit d C.Ca.a i∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (D+1))
    (hTrap:∀j:ℕ,criticalOrbit d C.Ca.a (s*j)∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (D+1+s))
    (hOldA:PeriodicLandingClosed hd a (littleFill S.base.left.L))
    (hOldB:PeriodicLandingClosed hd b (littleFill S.base.right.L)):
    ∃Snew:StrongPairedReturn d hd a b (n*s),
      littleFill Snew.base.left.L⊆littleFill S.base.left.L∧littleFill Snew.base.right.L⊆littleFill S.base.right.L∧
      ∃Na:LittleReturn d C.Ca.a s,∃Nb:LittleReturn d C.Cb.a s,
        (0:ℂ)∈littleFill Na∧(0:ℂ)∈littleFill Nb∧C.Ca.J '' littleFill Snew.base.left.L=littleFill Na∧
        C.Cb.J '' littleFill Snew.base.right.L=littleFill Nb∧
        (∀i < s,∀j < s,i≠j→Disjoint ((criticalIter d C.Ca.a)^[i] '' littleFill Na)
          ((criticalIter d C.Ca.a)^[j] '' littleFill Na))∧
        (∀i < s,∀j < s,i≠j→Disjoint ((criticalIter d C.Cb.a)^[i] '' littleFill Nb)
          ((criticalIter d C.Cb.a)^[j] '' littleFill Nb))∧
      PeriodicLandingClosed hd a (littleFill Snew.base.left.L)∧
      PeriodicLandingClosed hd b (littleFill Snew.base.right.L):=by
  have hTab(m j:ℕ):criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m↔
      criticalOrbit d C.Cb.a j∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' m:=by
    simpa only [centralPiece,criticalOrbit_zero] using GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeChartSelection.actual_shared_relative_chart_tableau hd ha hb hCut C m 0 j
      (show 0 < R/(d:ℝ)^m by positivity) (show 0 < R'/(d:ℝ)^m by positivity)
  have hRetB:=(hTab (D+1) s).1 hRet
  have hFirstB(i:ℕ)(hi:0 < i)(his:i < s):criticalOrbit d C.Cb.a i∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (D+1):=
    fun e=>hFirst i hi his ((hTab (D+1) i).2 e)
  have hTrapB(j:ℕ):=(hTab (D+1+s) (s*j)).1 (hTrap j)
  obtain ⟨Ra,hRa,hRaLe,Na,hVa,hUa,hEqA,h0A,hCA,hBA,hFA,hSkipA,hCapA,hPrimA⟩:=
    actual_trapped_primitive_branch_small_cap hd (show 0 < s by omega) C.Ca C.hxMod hR hShieldA hRet hFirst hTrap
  obtain ⟨Rb,hRb,hRbLe,Nb,hVb,hUb,hEqB,h0B,hCB,hBB,hFB,hSkipB,hCapB,hPrimB⟩:=
    actual_trapped_primitive_branch_small_cap hd (show 0 < s by omega) C.Cb C.hyMod hR' hShieldB hRetB hFirstB hTrapB
  obtain ⟨Ta,hNestA,hImgA,_,_⟩:=actual_lift_primitive_tracked_return hd S.base.hn (show 0 < s by omega)
    S.base.left C.Ca Na hEqA h0A hCA hBA hFA hSkipA hCapA hPrimA
  obtain ⟨Tb,hNestB,hImgB,_,_⟩:=actual_lift_primitive_tracked_return hd S.base.hn (show 0 < s by omega)
    S.base.right C.Cb Nb hEqB h0B hCB hBB hFB hSkipB hCapB hPrimB
  have hlt:n < n*s:=by have h:=Nat.mul_le_mul_left n hs;have hn:=S.base.hn;omega
  have haV:littleFill S.base.left.L⊆S.base.left.L.V:=
    (littleFill_subset_U S.base.left.L).trans (subset_closure.trans S.base.left.L.closureIn)
  have hbV:littleFill S.base.right.L⊆S.base.right.L.V:=
    (littleFill_subset_U S.base.right.L).trans (subset_closure.trans S.base.right.L.closureIn)
  have hA(z:ℂ)(hz:z∈littleFill S.base.left.L):z∈littleFill Ta.L↔C.Ca.J z∈littleFill Na:=by
    constructor
    · intro h;exact hImgA ▸ mem_image_of_mem C.Ca.J h
    · intro h
      obtain ⟨w,hw,he⟩:(C.Ca.J z)∈C.Ca.J '' littleFill Ta.L:=hImgA.symm ▸ h
      exact C.Ca.Ji (haV (hNestA hw)) (haV hz) he ▸ hw
  have hB(w:ℂ)(hw:w∈littleFill S.base.right.L):w∈littleFill Tb.L↔C.Cb.J w∈littleFill Nb:=by
    constructor
    · intro h;exact hImgB ▸ mem_image_of_mem C.Cb.J h
    · intro h
      obtain ⟨z,hz,he⟩:(C.Cb.J w)∈C.Cb.J '' littleFill Tb.L:=hImgB.symm ▸ h
      exact C.Cb.Ji (hbV (hNestB hz)) (hbV hw) he ▸ hz
  have hForward:EventualMarkTransfer (n:=n*s) hd a b (littleFill Ta.L) (littleFill Tb.L):=by
    intro m r k p hr hmk hnp u z w hu hzP hzL hwL hz
    have hzOld:=hNestA hz
    have hwOld:=S.forward hr hmk ((hlt.trans_le hnp).le) hu hzP hzL hwL hzOld
    exact (hB w hwOld).2 ((GeneralMultibrot.FullFiberSpecialized.ActualPairedPrimitiveLift.actual_primitive_model_survivor_membership hd hr ha hb hCut C Na Nb hRa hRb
      hUa hUb hu hzP (hlt.trans_le hnp) hzOld hwOld hzL hwL).1 ((hA z hzOld).1 hz))
  have hBackward:EventualMarkTransfer (n:=n*s) hd b a (littleFill Tb.L) (littleFill Ta.L):=by
    intro m r k p hr hmk hnp u w z hu hwP hwL hzL hw
    have hwOld:=hNestB hw
    have hzOld:=S.backward hr hmk ((hlt.trans_le hnp).le) hu hwP hwL hzL hwOld
    have hzP:=GeneralMultibrot.FullFiberSpecialized.ActualEventualMarkedSurvivorTransfer.actual_common_eventual_cycle_period hd hr hb ha (GeneralMultibrot.FullFiberCanonicalPair.canonicalPairEquivalent_symm hCut) hu hmk hwP hwL hzL
    exact (hA z hzOld).2 ((GeneralMultibrot.FullFiberSpecialized.ActualPairedPrimitiveLift.actual_primitive_model_survivor_membership hd hr ha hb hCut C Na Nb hRa hRb
      hUa hUb hu hzP (hlt.trans_le hnp) hzOld hwOld hzL hwL).2 ((hB w hwOld).1 hw))
  let B:PairedReturn d hd a b (n*s):=⟨Nat.mul_pos S.base.hn (by omega),Ta,Tb,eventualMarkTransfer_periodic hForward⟩
  let Tnew:StrongPairedReturn d hd a b (n*s):=⟨B,hForward,hBackward⟩
  obtain ⟨M,hM⟩:=GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeChartSelection.actual_shared_relative_puzzle_marking hd ha hb hCut C (D+1+s)
  have hShieldA':Disjoint (closure (centralPiece hd C.Ca.a (C.Ca.J C.x) Ra (D+1)))
      (completeRaySet hd C.Ca.a (pulledPhases d D (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)))):=
    hShieldA.mono_left (closure_mono (actual_central_piece_mono_height hd hRaLe))
  have hShieldB':Disjoint (closure (centralPiece hd C.Cb.a (C.Cb.J C.y) Rb (D+1)))
      (completeRaySet hd C.Cb.a (pulledPhases d D (actualLandedPhases d hd C.Cb.a (C.Cb.J C.y)))):=
    hShieldB.mono_left (closure_mono (actual_central_piece_mono_height hd hRbLe))
  have hNewA:PeriodicLandingClosed hd a (littleFill Ta.L):=by
    intro p w u hp hw E hE hEK hu hLand
    have hwOld:=hOldA hp hw hE (fun v hv=>by
      obtain ⟨z,hz,hzL⟩:=hEK v hv
      exact ⟨z,hNestA hz,hzL⟩) hu hLand
    exact actual_shielded_primitive_step_periodic_angle_landing hd (show 0<s by omega) hp ha
      M C.hxMod hRa hShieldA' Na hUa Ta hNestA hImgA hwOld hw hE hEK hu hLand
  have hNewB:PeriodicLandingClosed hd b (littleFill Tb.L):=by
    intro p w u hp hw E hE hEK hu hLand
    have hwOld:=hOldB hp hw hE (fun v hv=>by
      obtain ⟨z,hz,hzL⟩:=hEK v hv
      exact ⟨z,hNestB hz,hzL⟩) hu hLand
    exact actual_shielded_primitive_step_periodic_angle_landing hd (show 0<s by omega) hp hb
      (reverseMarking M) C.hyMod hRb hShieldB' Nb hUb Tb hNestB hImgB hwOld hw hE hEK hu hLand
  exact ⟨Tnew,hNestA,hNestB,Na,Nb,h0A,h0B,hImgA,hImgB,hPrimA,hPrimB,hNewA,hNewB⟩

end GeneralMultibrot.FullFiberSpecialized.ActualPairedPrimitiveLiftWithEndpointClosure

namespace GeneralMultibrot.FullFiberSpecialized.ActualPrimitivePrincipalWithEndpointClosure
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPairedPrimitiveNest
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualPairedPrimitiveLift
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualPeriodicLandingClosureInvariant
open GeneralMultibrot.ActualPairedPrimitiveLiftWithEndpointClosure
open GeneralMultibrot.ActualPrimitivePrincipalWithEndpointClosure
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualPrimitivePrincipalWithEndpointClosure.actual_principal_stage_stop_or_next_closed -/
theorem actual_principal_stage_stop_or_next_closed {d n:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R')
    (hOldA:PeriodicLandingClosed hd a (littleFill S.base.left.L))
    (hOldB:PeriodicLandingClosed hd b (littleFill S.base.right.L)):
    PrincipalStopClosed T∨∃T':PrincipalState C R R',PrincipalNext T T':=by
  classical
  have hTab(m j:ℕ):
      criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m↔
      criticalOrbit d C.Cb.a j∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' m:=by
    simpa only [centralPiece,criticalOrbit_zero] using T.2.tableau m 0 j
  by_cases ex:∃r:ℕ,0 < r∧criticalOrbit d C.Ca.a r∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1)
  · let r:=Nat.find ex
    have hr0:0 < r:=(Nat.find_spec ex).1
    have hRA:criticalOrbit d C.Ca.a r∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1):=(Nat.find_spec ex).2
    have hRB:=(hTab (T.1+1) r).1 hRA
    have hr:2≤r:=by
      by_contra! h
      have he:r=1:=by omega
      rw [he] at hRA
      exact actual_critical_value_outside_all_central_pieces hd C.Ca.ha C.hxMod C.hDivA T.2.hR _ hRA
    have hFA(i:ℕ)(hi:0 < i)(hir:i < r):criticalOrbit d C.Ca.a i∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1):=
      fun h=>(not_le_of_gt hir) (Nat.find_min' ex ⟨hi,h⟩)
    have hFB(i:ℕ)(hi:0 < i)(hir:i < r):criticalOrbit d C.Cb.a i∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1):=
      fun h=>hFA i hi hir ((hTab (T.1+1) i).2 h)
    have hMin:SharedMinimalReturn T r:=⟨hRA,hRB,fun i hi hir=>⟨hFA i hi hir,hFB i hi hir⟩⟩
    by_cases hTrap:SharedTrapped T r
    · obtain ⟨Tnew,hA,hB,Na,Nb,h0A,h0B,hImgA,hImgB,hPrimA,hPrimB,hCA,hCB⟩:=
        GeneralMultibrot.FullFiberSpecialized.ActualPairedPrimitiveLiftWithEndpointClosure.actual_paired_trapped_primitive_lift_with_endpoint_closure hd hr ha hb hCut C T.2.hR T.2.hS T.2.avoidA T.2.avoidB hRA hFA hTrap.1 hOldA hOldB
      exact Or.inl (Or.inr ⟨r,hr,hMin,hTrap,⟨Tnew,hA,hB,Na,Nb,h0A,h0B,hImgA,hImgB,hPrimA,hPrimB⟩,hCA,hCB⟩)
    · obtain ⟨La,hVA,hUA,hEqA,hCA,hBA,hFullA,hSkipA,hAvoidA⟩:=
        actual_primitive_central_first_return_branch hd hr0 T.2.ha T.2.hx T.2.hR T.2.avoidA hRA hFA
      obtain ⟨Lb,hVB,hUB,hEqB,hCB,hBB,hFullB,hSkipB,hAvoidB⟩:=
        actual_primitive_central_first_return_branch hd hr0 T.2.hb T.2.hy T.2.hS T.2.avoidB hRB hFB
      have eA:La.U=centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+r+1):=by rw [hUA,show T.1+1+r=T.1+r+1 by omega]
      have eB:Lb.U=centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+r+1):=by rw [hUB,show T.1+1+r=T.1+r+1 by omega]
      let T':PrincipalState C R R':=⟨T.1+r,⟨T.2.ha,T.2.hb,T.2.hx,T.2.hy,T.2.hR,T.2.hS,T.2.tableau,eA ▸ hAvoidA,eB ▸ hAvoidB⟩⟩
      exact Or.inr ⟨T',r,hr,rfl,hMin,hTrap⟩
  · exact Or.inl (Or.inl ⟨fun r hr h=>ex ⟨r,hr,h⟩,fun r hr h=>ex ⟨r,hr,(hTab (T.1+1) r).2 h⟩⟩)

end GeneralMultibrot.FullFiberSpecialized.ActualPrimitivePrincipalWithEndpointClosure

namespace GeneralMultibrot.FullFiberSpecialized.ActualPrimitivePrincipalWithEndpointClosure
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPairedPrimitiveNest
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualPairedPrimitiveLift
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualPeriodicLandingClosureInvariant
open GeneralMultibrot.ActualPairedPrimitiveLiftWithEndpointClosure
open GeneralMultibrot.ActualPrimitivePrincipalWithEndpointClosure
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 4000000

/- Exact original declaration: GeneralMultibrot.ActualPrimitivePrincipalWithEndpointClosure.actual_principal_census_closed -/
theorem actual_principal_census_closed {d n:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R')
    (hOldA:PeriodicLandingClosed hd a (littleFill S.base.left.L))
    (hOldB:PeriodicLandingClosed hd b (littleFill S.base.right.L)):
    (∃m:ℕ,∃V:ℕ→PrincipalState C R R',V 0=T∧(∀i < m,PrincipalNext (V i) (V (i+1)))∧PrincipalStopClosed (V m))∨
    (∃V:ℕ→PrincipalState C R R',V 0=T∧(∀i:ℕ,PrincipalNext (V i) (V (i+1)))∧∀i:ℕ,T.1+2*i≤(V i).1):=by
  classical
  let next(A:PrincipalState C R R') : PrincipalState C R R':=
    if h:PrincipalStopClosed A then A else Classical.choose ((GeneralMultibrot.FullFiberSpecialized.ActualPrimitivePrincipalWithEndpointClosure.actual_principal_stage_stop_or_next_closed hd ha hb hCut A hOldA hOldB).resolve_left h)
  let V:ℕ→PrincipalState C R R':=fun i=>next^[i] T
  have hV0:V 0=T:=rfl
  have hStep(i:ℕ)(h:¬PrincipalStopClosed (V i)):PrincipalNext (V i) (V (i+1)):=by
    have he:V (i+1)=next (V i):=by simp only [V,iterate_succ_apply']
    rw [he]
    simpa only [next,dif_neg h] using Classical.choose_spec ((GeneralMultibrot.FullFiberSpecialized.ActualPrimitivePrincipalWithEndpointClosure.actual_principal_stage_stop_or_next_closed hd ha hb hCut (V i) hOldA hOldB).resolve_left h)
  by_cases h:∃i:ℕ,PrincipalStopClosed (V i)
  · let m:=Nat.find h
    exact Or.inl ⟨m,V,hV0,fun i hi=>hStep i (fun he=>(not_le_of_gt hi) (Nat.find_min' h he)),Nat.find_spec h⟩
  · have hN(i:ℕ):PrincipalNext (V i) (V (i+1)):=hStep i (fun e=>h ⟨i,e⟩)
    refine Or.inr ⟨V,hV0,hN,?_⟩
    intro i
    induction i with
    | zero=>simp [hV0]
    | succ i ih=>
      obtain ⟨r,hr,he,_,_⟩:=hN i
      omega

end GeneralMultibrot.FullFiberSpecialized.ActualPrimitivePrincipalWithEndpointClosure

namespace GeneralMultibrot.FullFiberSpecialized.ActualEventualMarkedSurvivorTransfer
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualHybridChildSurvivorCharacterization
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3000000

/- Exact original declaration: GeneralMultibrot.ActualEventualMarkedSurvivorTransfer.actual_eventual_higher_mark_ancestor_side_equiv -/
theorem actual_eventual_higher_mark_ancestor_side_equiv {d m r s k p t:ℕ} (hd:2≤d) (hr:0<r) (hs:0<s)
    {a b z w u x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (hu:u∈eventualPhaseSet d m r) (hz:ExactPeriodicPoint d a (orbitPoint d a z k) p)
    (hx:ExactPeriodicPoint d a x t) (hpt:t<p)
    (hza:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwb:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w))
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d 0 s) (hB:phaseAngle B∈eventualPhaseSet d 0 s) (j:ℕ):
    orbitPoint d a z j∈gapSector hd a x A B↔orbitPoint d b w j∈gapSector hd b y A B:=by
  let v:=u^(d^j)
  let N:=r*s
  have hN:0<N:=Nat.mul_pos hr hs
  have hv:v∈eventualPhaseSet d m N:=eventualPhaseSet_period_mul (eventualPhaseSet_pow_forward hu j) s
  have lift (η:ℂ)(hη:η∈eventualPhaseSet d 0 s):η∈eventualPhaseSet d m N:=by
    have e:η∈eventualPhaseSet d 0 N:=by dsimp [N];rw [Nat.mul_comm];exact eventualPhaseSet_period_mul hη r
    exact eventualPhaseSet_of_early_periodicity (d:=d) (m:=m) (j:=0) (Nat.zero_le m) e.1 e.2
  have haV:=image_ray_lands hd (globalChart d hd) ha.1 hu.1 j hza
  have hbV:=image_ray_lands hd (globalChart d hd) hb.1 hu.1 j hwb
  have hAvoid:orbitPoint d a z j≠x:=actual_eventual_cycle_avoids_lower_period hz hx hpt.ne' j
  have hAvoidA:¬ActualColand d hd a (phaseAngle A) v:=by
    rintro ⟨v',h1,h2⟩
    exact hAvoid ((tendsto_nhds_unique haV h2).trans (tendsto_nhds_unique h1 hAa))
  have hAvoidB:¬ActualColand d hd a (phaseAngle B) v:=by
    rintro ⟨v',h1,h2⟩
    exact hAvoid ((tendsto_nhds_unique haV h2).trans (tendsto_nhds_unique h1 hBa))
  have he:=GeneralMultibrot.FullFiberSpecialized.ActualCommonMarkedSectorTransfer.actual_shared_ray_pair_marked_endpoint_side hd hN ha hb hCut hAB hB1 hAa hBa hAb hBb (lift _ hA) (lift _ hB) hv hAvoidA hAvoidB
  rwa [landingPoint_eq haV,landingPoint_eq hbV] at he

end GeneralMultibrot.FullFiberSpecialized.ActualEventualMarkedSurvivorTransfer

namespace GeneralMultibrot.FullFiberSpecialized.ActualEventualMarkedSurvivorTransfer
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualHybridChildSurvivorCharacterization
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3000000

/- Exact original declaration: GeneralMultibrot.ActualEventualMarkedSurvivorTransfer.actual_next_eventualMarkTransfer -/
theorem actual_next_eventualMarkTransfer {d n q:ℕ} (hd:2≤d) (hn:0<n) (hq:2≤q)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {K K' C C':Set ℂ} (hOld:EventualMarkTransfer (n:=n) hd a b K K')
    (hNest:C⊆K)
    (hx:ExactPeriodicPoint d a x n) (hy:ExactPeriodicPoint d b y n)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d 0 (n*q))
    (hB:phaseAngle B∈eventualPhaseSet d 0 (n*q))
    (hSurvA:∀z∈K,(∀j:ℕ,orbitPoint d a z (n+n*q*j)≠x)→
      (z∈C↔∀j:ℕ,orbitPoint d a z (n+n*q*j)∈gapSector hd a x A B))
    (hSurvB:∀w∈K',(∀j:ℕ,orbitPoint d b w (n+n*q*j)≠y)→
      (w∈C'↔∀j:ℕ,orbitPoint d b w (n+n*q*j)∈gapSector hd b y A B)) :
    EventualMarkTransfer (n:=n*q) hd a b C C':=by
  intro m r k p hr hmk hp u z w hu hz hza hwb hzC
  have hnq:n<n*q:=by have he:=Nat.mul_le_mul_left n hq;omega
  have hnp:n<p:=hnq.trans_le hp
  have hwK:=hOld hr hmk hnp.le hu hz hza hwb (hNest hzC)
  have hw:=GeneralMultibrot.FullFiberSpecialized.ActualEventualMarkedSurvivorTransfer.actual_common_eventual_cycle_period hd hr ha hb hCut hu hmk hz hza hwb
  have hAvoidA(j:ℕ):orbitPoint d a z (n+n*q*j)≠x:=actual_eventual_cycle_avoids_lower_period hz hx hnp.ne' _
  have hAvoidB(j:ℕ):orbitPoint d b w (n+n*q*j)≠y:=actual_eventual_cycle_avoids_lower_period hw hy hnp.ne' _
  have hSideA:∀j:ℕ,orbitPoint d a z (n+n*q*j)∈gapSector hd a x A B:=(hSurvA z (hNest hzC) hAvoidA).1 hzC
  apply (hSurvB w hwK hAvoidB).2
  intro j
  exact (GeneralMultibrot.FullFiberSpecialized.ActualEventualMarkedSurvivorTransfer.actual_eventual_higher_mark_ancestor_side_equiv hd hr (Nat.mul_pos hn (by omega)) ha hb hCut hu hz hx hnp
    hza hwb hAB hB1 hAa hBa hAb hBb hA hB _).1 (hSideA j)

end GeneralMultibrot.FullFiberSpecialized.ActualEventualMarkedSurvivorTransfer

namespace GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeMixedEntryResiduesClosed
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCommonInitialPortrait GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.ActualCommonRayPairOrbitTransfer GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualHybridChildSurvivorCharacterization
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualIntrinsicDividerCharacteristic GeneralMultibrot.ActualHybridIntrinsicDivider
open GeneralMultibrot.ActualLiftSatelliteModelSurvivors GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualPairedSatelliteLift GeneralMultibrot.ActualSuppliedChartCommonCharacteristic
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualPairedPrimitiveNest
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualCommonFirstKingdomItinerary
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPrimitiveFirstKingdomCompact
open GeneralMultibrot.ActualFixedSatelliteOrbitCriterion GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualSharedRelativeMixedEntryMarked
open GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer GeneralMultibrot.ActualSatelliteModelResidue
open GeneralMultibrot.ActualSatelliteSelectedLiftClosed
open GeneralMultibrot.ActualSharedRelativeMixedEntryResiduesClosed
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 5000000

/- Exact original declaration: GeneralMultibrot.ActualSharedRelativeMixedEntryResiduesClosed.actual_shared_relative_satellite_or_primitive_entry_residues_closed -/
theorem actual_shared_relative_satellite_or_primitive_entry_residues_closed {d n:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    {Sfull:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts Sfull)
    {R R':ℝ} (hR:0 < R) (hR':0 < R'):
    (∃q:ℕ,2≤q∧∃T:StrongPairedReturn d hd a b (n*q),
        littleFill T.base.left.L⊆littleFill Sfull.base.left.L∧littleFill T.base.right.L⊆littleFill Sfull.base.right.L∧
        C.x∈littleFill T.base.left.L∧C.y∈littleFill T.base.right.L∧
        ∃ A B:ℝ,NextGap (landingAngles d hd a C.x) A B∧NextGap (landingAngles d hd b C.y) A B∧B<A+1∧
          (phaseAngle A)^(d^(n*q))=phaseAngle A∧
          (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→n*q≤j)∧
          (criticalIter d a)^[n] 0∈gapSector hd a C.x A B∧
          (criticalIter d b)^[n] 0∈gapSector hd b C.y A B∧
          ((criticalIter d a)^[n])^[q] 0∈gapSector hd a C.x B (A+1)∧
          ((criticalIter d b)^[n])^[q] 0∈gapSector hd b C.y B (A+1)∧
          (((criticalIter d a)^[n]) '' littleFill T.base.left.L)⊆closure (gapSector hd a C.x A B)∧
          (((criticalIter d b)^[n]) '' littleFill T.base.right.L)⊆closure (gapSector hd b C.y A B)∧
          (∀z∈littleFill Sfull.base.left.L,(∀j:ℕ,orbitPoint d a z (n+n*q*j)≠C.x)→
            (z∈littleFill T.base.left.L↔∀j:ℕ,orbitPoint d a z (n+n*q*j)∈gapSector hd a C.x A B))∧
          (∀z∈littleFill Sfull.base.right.L,(∀j:ℕ,orbitPoint d b z (n+n*q*j)≠C.y)→
            (z∈littleFill T.base.right.L↔∀j:ℕ,orbitPoint d b z (n+n*q*j)∈gapSector hd b C.y A B))∧
          ∃X:Set ℂ,X.Finite∧X⊆pulledPhases d 0 (actualLandedPhases d hd a C.x)∧
            ∀j:ℕ,¬q∣j → criticalOrbit d a (n*j)∉connectedComponentIn (puzzleRegion hd a X 1) 0)∨
      ∃r:ℕ,0 < r∧NoncentralHit hd C.Ca.a (C.Ca.J C.x) R r∧NoncentralHit hd C.Cb.a (C.Cb.J C.y) R' r∧
        (∀j < r,¬NoncentralHit hd C.Ca.a (C.Ca.J C.x) R j∧¬NoncentralHit hd C.Cb.a (C.Cb.J C.y) R' j)∧
        NoncentralKingdomData hd C.Ca.a (C.Ca.J C.x) R r∧NoncentralKingdomData hd C.Cb.a (C.Cb.J C.y) R' r∧
        Nonempty (PrimitiveNestPair hd C.Ca.a C.Cb.a (C.Ca.J C.x) (C.Cb.J C.y) R R' r)∧
        Nonempty (ModelSatelliteTestFailure C):=by
  classical
  let S:=Sfull.base
  let La:=S.left.L
  let Lb:=S.right.L
  let a':=C.Ca.a
  let b':=C.Cb.a
  let Ja:=C.Ca.J
  let Jb:=C.Cb.J
  let Va:=C.Ca.V0
  let Vb:=C.Cb.V0
  let x:=C.x
  let y:=C.y
  have ha':a'∈RepellingInfinite d:=C.Ca.ha
  have hb':b'∈RepellingInfinite d:=C.Cb.ha
  have hxK:x∈littleFill La:=C.hxK
  have hyK:y∈littleFill Lb:=C.hyK
  have hx:ExactPeriodicPoint d a x n:=C.hxP
  have hy:ExactPeriodicPoint d b y n:=C.hyP
  have hJa0:=C.Ca.J0
  have hJb0:=C.Cb.J0
  have hJac:=C.Ca.Jc
  have hJbc:=C.Cb.Jc
  have hJai:=C.Ca.Ji
  have hJbi:=C.Cb.Ji
  have hVao:=C.Ca.Vo
  have hVbo:=C.Cb.Vo
  have hKaVa:=C.Ca.KV
  have hKbVb:=C.Cb.KV
  have hVaU:=C.Ca.VU
  have hVbU:=C.Cb.VU
  have hConja:=C.Ca.Conj
  have hConjb:=C.Cb.Conj
  have hImga:=C.Ca.Img
  have hImgb:=C.Cb.Img
  have hOpena:=C.Ca.OpenJ
  have hOpenb:=C.Cb.OpenJ
  have hJx:Ja x≠0:=by
    intro he
    have hFix:criticalIter d a' (Ja x)=Ja x:=C.hxMod.periodic.2
    rw [he] at hFix
    have h0:(criticalOrbit d a' 1)=(criticalOrbit d a' 0):=by simpa [criticalOrbit] using hFix
    have e:=ha'.2.2 h0
    omega
  have hDiv:=C.hDivA
  have hAvoidA:=actual_return_orbit_avoids_periodic ha hx.periodic
  obtain ⟨q,hq,Ha,A,B,P,Q,hBij,hPhase,hG,hB1,hAP,hAM,hCrit,hPQ,hQ1,hEnds,hSel,ha'S,hRep,Pper,Pmin,hRec,hOpp⟩:=
    actual_intrinsic_divider_selects_characteristic hd S.hn ha.1 ha'.1 La S.left.h0 hxK
      hx (ha.2.1 x n hx.periodic) hJa0 hJac hJai hOpena hImga hVao hKaVa hVaU hConja hJx hDiv hAvoidA
  have hnq:0 < n*q:=Nat.mul_pos S.hn (by omega)
  have hA:phaseAngle A∈eventualPhaseSet d 0 (n*q):=⟨norm_phaseAngle A,by simpa using hAP⟩
  have hBP:(phaseAngle B)^(d^(n*q))=phaseAngle B:=
    periodic_anchor_forces_every_landing_phase hd ha.1 hx (norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 x n hx.periodic)).ne'))
      hnq (norm_phaseAngle A) (norm_phaseAngle B) hG.1 hG.2.1 hAP
  have hB:phaseAngle B∈eventualPhaseSet d 0 (n*q):=⟨norm_phaseAngle B,by simpa using hBP⟩
  have hPortrait:landingAngles d hd a x=landingAngles d hd b y:=by
    ext θ
    constructor
    · intro h
      exact (C.hΘ ▸ (show phaseAngle θ∈actualLandedPhases d hd a x from ⟨norm_phaseAngle θ,h⟩) :
        phaseAngle θ∈actualLandedPhases d hd b y).2
    · intro h
      exact (C.hΘ.symm ▸ (show phaseAngle θ∈actualLandedPhases d hd b y from ⟨norm_phaseAngle θ,h⟩) :
        phaseAngle θ∈actualLandedPhases d hd a x).2
  have hG':NextGap (landingAngles d hd b y) A B:=hPortrait ▸ hG
  have hSide(j:ℕ):((criticalIter d a)^[n])^[j] 0∈gapSector hd a x A B↔
    ((criticalIter d b)^[n])^[j] 0∈gapSector hd b y A B:=
    GeneralMultibrot.FullFiberSpecialized.ActualCommonRayPairOrbitTransfer.actual_shared_ray_pair_returnOrbit_side hd hnq ha hb hCut hG.2.2.1 hB1 hG.1 hG.2.1 hG'.1 hG'.2.1 hA hB n j
  have hCritB:(criticalIter d b)^[n] 0∈gapSector hd b y A B:=by
    have h:=hSide 1
    simpa only [iterate_one] using h.1 (by simpa only [iterate_one] using hCrit)
  have hA1:phaseAngle (A+1)=phaseAngle A:=by simpa using phaseAngle_add_int A 1
  have hA1a:A+1∈landingAngles d hd a x:=by simpa using landingAngles_add_int hG.1 1
  have hA1b:A+1∈landingAngles d hd b y:=by simpa using landingAngles_add_int hG'.1 1
  have hA1E:phaseAngle (A+1)∈eventualPhaseSet d 0 (n*q):=hA1.symm ▸ hA
  have hOppB:((criticalIter d b)^[n])^[q] 0∈gapSector hd b y B (A+1):=
    (GeneralMultibrot.FullFiberSpecialized.ActualCommonRayPairOrbitTransfer.actual_shared_ray_pair_returnOrbit_side hd hnq ha hb hCut hB1 (by linarith [hG.2.2.1]:A+1 < B+1)
      hG.2.1 hA1a hG'.2.1 hA1b hB hA1E n q).1 hOpp
  have hAvoidB:=actual_return_orbit_avoids_periodic hb hy.periodic
  obtain ⟨Hb,P',Q',hBij',hCard',hPhase',hPQ',hQ1',hEnds',hSel',hb'S,hRep',Pper',Pmin',hRec',hOpp'⟩:=
    actual_supplied_chart_common_characteristic hd S.hn hq hb.1 hb'.1 Lb S.right.h0 hyK
      hy (hb.2.1 y n hy.periodic) hJb0 hJbc hJbi hOpenb hImgb hVbo hKbVb hVbU hConjb
      hG' hB1 hAP hAM hCritB hOppB hAvoidB
  have hIt(j:ℕ):((criticalIter d a)^[n])^[q*j+1] 0∈gapSector hd a x A B↔
    ((criticalIter d b)^[n])^[q*j+1] 0∈gapSector hd b y A B:=hSide _
  have hModelA(j:ℕ):((criticalIter d a)^[n])^[q*j+1] 0∈gapSector hd a x A B↔
    ((criticalIter d a')^[q])^[j] a'∈gapSector hd a' (Ja x) P Q:=by
    simpa only [←iterate_mul] using hRec (q*j)
  have hModelB(j:ℕ):((criticalIter d b)^[n])^[q*j+1] 0∈gapSector hd b y A B↔
    ((criticalIter d b')^[q])^[j] b'∈gapSector hd b' (Jb y) P' Q':=by
    simpa only [←iterate_mul] using hRec' (q*j)
  let Test(j:ℕ):Prop:=((criticalIter d a)^[n])^[q*j+1] 0∈gapSector hd a x A B
  by_cases hOrb:∀j:ℕ,Test j
  · have hOrbA(j:ℕ):((criticalIter d a')^[q])^[j] a'∈gapSector hd a' (Ja x) P Q:=(hModelA j).1 (hOrb j)
    have hOrbB(j:ℕ):((criticalIter d b')^[q])^[j] b'∈gapSector hd b' (Jb y) P' Q':=(hModelB j).1 ((hIt j).1 (hOrb j))
    obtain ⟨Ta,hNestA,hxA,hClA,hSa⟩:=actual_lift_selected_tracked_satellite_closed hd S.hn hq ha ha' S.left hxK hx
      hJa0 hJac hJai hVao hKaVa hVaU hOpena hConja hImga hG hB1 hAP hAM hPQ hQ1 hSel Pper Pmin hOrbA
    obtain ⟨Tb,hNestB,hyB,hClB,hSb⟩:=actual_lift_selected_tracked_satellite_closed hd S.hn hq hb hb' S.right hyK hy
      hJb0 hJbc hJbi hVbo hKbVb hVbU hOpenb hConjb hImgb hG' hB1 hAP hAM hPQ' hQ1' hSel' Pper' Pmin' hOrbB
    have hFor:EventualMarkTransfer (n:=n*q) hd a b (littleFill Ta.L) (littleFill Tb.L):=
      GeneralMultibrot.FullFiberSpecialized.ActualEventualMarkedSurvivorTransfer.actual_next_eventualMarkTransfer hd S.hn hq ha hb hCut Sfull.forward hNestA hx hy
        hG.2.2.1 hB1 hG.1 hG.2.1 hG'.1 hG'.2.1 hA hB hSa hSb
    have hBack:EventualMarkTransfer (n:=n*q) hd b a (littleFill Tb.L) (littleFill Ta.L):=
      GeneralMultibrot.FullFiberSpecialized.ActualEventualMarkedSurvivorTransfer.actual_next_eventualMarkTransfer hd S.hn hq hb ha (GeneralMultibrot.FullFiberCanonicalPair.canonicalPairEquivalent_symm hCut) Sfull.backward hNestB hy hx
        hG'.2.2.1 hB1 hG'.1 hG'.2.1 hG.1 hG.2.1 hA hB hSb hSa
    let T:PairedReturn d hd a b (n*q):=⟨hnq,Ta,Tb,eventualMarkTransfer_periodic hFor⟩
    have hEx:=actual_satellite_nonmultiple_residue_outside_central_piece hd hq ha'.1 C.hxMod.periodic.2
      hRep hPQ hQ1 ha'S Pper Pmin hOrbA hR
    obtain ⟨X,hX,hEq,hIt⟩:=GeneralMultibrot.FullFiberSpecialized.ActualRelativePhysicalPuzzleTransfer.actual_shared_relative_physical_itinerary hd ha hb hCut C 0 hR
    have hSub:X⊆pulledPhases d 0 (actualLandedPhases d hd a C.x):=by
      intro u hu
      rw [hEq] at hu
      obtain ⟨v,hv,hunit,hpow,_⟩:=mem_iUnion₂.1 hu
      have hp:u=v:=by simpa only [Nat.mul_zero,pow_zero,pow_one] using hpow
      exact ⟨hunit,by simpa only [pow_zero,pow_one,hp] using hv⟩
    have hResidue:∀j:ℕ,¬q∣j→criticalOrbit d a (n*j)∉connectedComponentIn (puzzleRegion hd a X 1) 0:=by
      intro j hj h
      have hm:=(hIt 0 j).1 (by simpa only [Nat.mul_zero,criticalOrbit_zero] using h)
      exact hEx j hj (by simpa only [centralPiece,Nat.mul_zero,criticalOrbit_zero,pow_zero,div_one] using hm)
    exact Or.inl ⟨q,hq,⟨T,hFor,hBack⟩,hNestA,hNestB,hxA,hyB,A,B,hG,hG',hB1,hAP,hAM,hCrit,hCritB,hOpp,hOppB,
      hClA,hClB,hSa,hSb,X,hX,hSub,hResidue⟩
  · have hNo:¬∀j:ℕ,((criticalIter d a')^[q])^[j] a'∈gapSector hd a' (Ja x) P Q:=by
      intro horb
      exact hOrb (fun j=>(hModelA j).2 (horb j))
    have hNoB:¬∀j:ℕ,((criticalIter d b')^[q])^[j] b'∈gapSector hd b' (Jb y) P' Q':=by
      intro horb
      exact hOrb (fun j=>(hIt j).2 ((hModelB j).2 (horb j)))
    have hFix:criticalIter d a' (Ja x)=Ja x:=C.hxMod.periodic.2
    obtain ⟨U,W,hUW,hW1,h0U,_,_,k,_,_,hk0,hk1⟩:=
      actual_first_value_escape_in_critical_depth_zero hd hq ha'.1 hFix hRep hR hPQ hQ1 ha'S Pper Pmin hNo
    have hTheta0:pulledPhases d 0 (actualLandedPhases d hd a' (Ja x))=actualLandedPhases d hd a' (Ja x):=by
      ext u
      simp only [pulledPhases,mem_setOf_eq,pow_zero,pow_one]
      exact ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩
    have hDepth0:centralPiece hd a' (Ja x) R 0=sectorBelow hd a' U W R (Ja x):=by
      rw [centralPiece,hTheta0,pow_zero,div_one]
      exact actual_central_depth_zero_eq_critical_gap hd ha'.1 hR hUW hW1 h0U
    have hDepth1:centralPiece hd a' (Ja x) R 1=criticalIter d a' ⁻¹' sectorBelow hd a' P Q R (Ja x):=by
      rw [centralPiece,pow_one]
      exact actual_central_depth_one_full_preimage hd ha'.1 hR hPQ hQ1 ha'S
    have hex:∃r:ℕ,NoncentralHit hd a' (Ja x) R r:=by
      refine ⟨q*(k+1),?_⟩
      have hK:criticalOrbit d a' (q*(k+1))∈filledJuliaSet d a':=criticalOrbit_in_filled_of_connected hd ha'.1 _
      rw [NoncentralHit,hDepth0,hDepth1]
      refine ⟨⟨hk0,?_⟩,hk1⟩
      change greenPotential d a' (criticalOrbit d a' (q*(k+1))) < R
      rw [greenPotential_zero_of_mem_filled hd hK]
      exact hR
    let r:=Nat.find hex
    have hrA:NoncentralHit hd a' (Ja x) R r:=Nat.find_spec hex
    have hT(m k l:ℕ):
        criticalOrbit d a' l∈connectedComponentIn (puzzleRegion hd a'
          (pulledPhases d m (actualLandedPhases d hd a' (Ja x))) (R/(d:ℝ)^m)) (criticalOrbit d a' k)↔
        criticalOrbit d b' l∈connectedComponentIn (puzzleRegion hd b'
          (pulledPhases d m (actualLandedPhases d hd b' (Jb y))) (R'/(d:ℝ)^m)) (criticalOrbit d b' k):=
      GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeChartSelection.actual_shared_relative_chart_tableau hd ha hb hCut C m k l (by positivity) (by positivity)
    have hTab(m j:ℕ):criticalOrbit d a' j∈centralPiece hd a' (Ja x) R m↔
        criticalOrbit d b' j∈centralPiece hd b' (Jb y) R' m:=by
      simpa only [centralPiece,criticalOrbit_zero] using hT m 0 j
    have hCommon(j:ℕ):NoncentralHit hd a' (Ja x) R j↔NoncentralHit hd b' (Jb y) R' j:=by
      simp only [NoncentralHit,hTab 0 j,hTab 1 j]
    have hrB:NoncentralHit hd b' (Jb y) R' r:=(hCommon r).1 hrA
    have hr:0 < r:=by
      by_contra! h0
      have he:r=0:=by omega
      rw [he] at hrA
      apply hrA.2
      rw [criticalOrbit_zero]
      exact mem_connectedComponentIn (by simpa only [centralPiece,criticalOrbit_zero] using
        actual_criticalOrbit_avoids_fixed_depth_cut hd ha' C.hxMod.periodic.2 hR 0 1)
    have hFirstA(j:ℕ)(hj:j < r):¬NoncentralHit hd a' (Ja x) R j:=fun he=>
      (not_le_of_gt hj) (Nat.find_min' hex he)
    have hFirstB(j:ℕ)(hj:j < r):¬NoncentralHit hd b' (Jb y) R' j:=fun he=>hFirstA j hj ((hCommon j).2 he)
    have hDataA:=actual_minimal_noncentral_kingdom hd hr ha' C.hxMod C.hDivA hR hrA hFirstA
    have hDataB:=actual_minimal_noncentral_kingdom hd hr hb' C.hyMod C.hDivB hR' hrB hFirstB
    have hShieldA:Disjoint (closure (centralPiece hd a' (Ja x) R (r+1)))
      (completeRaySet hd a' (pulledPhases d r (actualLandedPhases d hd a' (Ja x)))):=by
      have e:=actual_first_kingdom_eq_critical_piece hd ha' C.hxMod.periodic.2 hR r
      have he:firstKingdom hd a' (Ja x) R r=centralPiece hd a' (Ja x) R (r+1):=by
        simpa only [centralPiece,Nat.add_comm 1 r] using e
      rw [←he]
      exact hDataA.2.2.2.2.2.1
    have hShieldB:Disjoint (closure (centralPiece hd b' (Jb y) R' (r+1)))
      (completeRaySet hd b' (pulledPhases d r (actualLandedPhases d hd b' (Jb y)))):=by
      have e:=actual_first_kingdom_eq_critical_piece hd hb' C.hyMod.periodic.2 hR' r
      have he:firstKingdom hd b' (Jb y) R' r=centralPiece hd b' (Jb y) R' (r+1):=by
        simpa only [centralPiece,Nat.add_comm 1 r] using e
      rw [←he]
      exact hDataB.2.2.2.2.2.1
    exact Or.inr ⟨r,hr,hrA,hrB,fun j hj=>⟨hFirstA j hj,hFirstB j hj⟩,hDataA,hDataB,
      ⟨⟨ha',hb',C.hxMod,C.hyMod,hR,hR',hT,hShieldA,hShieldB⟩⟩,
      ⟨⟨q,hq,P,Q,P',Q',hPQ,hQ1,ha'S,Pper,Pmin,hNo,hPQ',hQ1',hb'S,Pper',Pmin',hNoB⟩⟩⟩

end GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeMixedEntryResiduesClosed

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSIdentityDividingEndpointCensus
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDensity
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualSharedRelativeMixedEntryMarked
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualGlobalInitialTracked
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualGlobalMixedCensus
open GeneralMultibrot.ActualPrimitiveMixedDeepReturns GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedPhysicalStageTowerMarked
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualSharedRelativeMixedEntryResidues
open GeneralMultibrot.ActualPrimitivePrefixResidue GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualMarkedMixedDividingCensus GeneralMultibrot.ActualAKLSSharedNormalizedCharts
open GeneralMultibrot.ActualAKLSPeriodOneIdentity
open GeneralMultibrot.ActualAKLSIdentityDividingCensus
open GeneralMultibrot.ActualPrimitivePrincipalWithEndpointClosure
open GeneralMultibrot.ActualPeriodicLandingClosureInvariant
open GeneralMultibrot.ActualSharedRelativeMixedEntryResiduesClosed
open GeneralMultibrot.ActualSatelliteStepPeriodicEndpoint
open GeneralMultibrot.ActualAKLSIdentityDividingEndpointCensus
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2800000

/- Exact original declaration: GeneralMultibrot.ActualAKLSIdentityDividingEndpointCensus.actual_identity_normalized_endpoint_mixed_dividing_stop_or_next -/
theorem actual_identity_normalized_endpoint_mixed_dividing_stop_or_next {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (A:MixedState d hd a b)(hOld:EndpointPair A):
    IdentityNormalizedMarkedMixedStop A∨∃B:MixedState d hd a b,DividingMixedNext A B∧EndpointPair B:=by
  obtain ⟨C,hMain,bA,bB,α,β,hAQC,hBQC,hα,hβ,hαInf,hβInf⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSIdentityDividingCensus.actual_normalized_charts_main_identity hd ha hb hCut A
  rcases GeneralMultibrot.FullFiberSpecialized.ActualSharedRelativeMixedEntryResiduesClosed.actual_shared_relative_satellite_or_primitive_entry_residues_closed hd ha hb hCut C one_pos one_pos with hSat|hPrim
  · obtain ⟨r,hr,T,hA,hB,hx,hy,θ,φ,hG,hG',hB1,hAP,hAM,hCritA,hCritB,hOppA,hOppB,hClA,hClB,hSa,hSb,X,hX,hSub,hResidue⟩:=hSat
    let B:MixedState d hd a b:=⟨A.1*r,T⟩
    have hNext:MixedNext A B:=⟨r,hr,T,rfl,hA,hB,C,Or.inl ⟨hx,hy⟩⟩
    have hRaw:ActualSatelliteStep hd A B:=
      ⟨r,hr,rfl,hA,hB,C.x,hx,C.y,hy,C.hxP,C.hyP,θ,φ,hG,hG',hB1,hAP,hAM,hCritA,hCritB,hOppA,hOppB⟩
    have hEvent:X⊆pulledPhases d 0 (dividingPhases d hd a (A.1*C.q)):=phase_subset_dividing_of_portrait C hSub
    have hNewA:PeriodicLandingClosed hd a (littleFill T.base.left.L):=by
      intro p w u hp hw E hE hEK hu hLand
      have hwOld:=hOld.1 hp hw hE (fun v hv=>by
        obtain ⟨z,hz,hzL⟩:=hEK v hv
        exact ⟨z,hA hz,hzL⟩) hu hLand
      exact actual_satellite_step_periodic_angle_landing hd A.2.base.hn hr hp ha
        A.2.base.left T.base.left hA hx C.hxP hG.2.2.1 hB1 hG.1 hG.2.1 hAP hClA hSa
        hwOld hw hE hEK hu hLand
    have hNewB:PeriodicLandingClosed hd b (littleFill T.base.right.L):=by
      intro p w u hp hw E hE hEK hu hLand
      have hwOld:=hOld.2 hp hw hE (fun v hv=>by
        obtain ⟨z,hz,hzL⟩:=hEK v hv
        exact ⟨z,hB hz,hzL⟩) hu hLand
      exact actual_satellite_step_periodic_angle_landing hd A.2.base.hn hr hp hb
        A.2.base.right T.base.right hB hy C.hyP hG'.2.2.1 hB1 hG'.1 hG'.2.1 hAP hClB hSb
        hwOld hw hE hEK hu hLand
    exact Or.inr ⟨B,⟨⟨hNext,Or.inr hRaw⟩,r,hr,rfl,0,A.1*C.q,
      Nat.mul_pos A.2.base.hn (by have:=C.hq;omega),X,hEvent,hResidue⟩,hNewA,hNewB⟩
  · obtain ⟨k,hk,hrA,hrB,hBefore,hDataA,hDataB,⟨N⟩,hFailure⟩:=hPrim
    let E:PrincipalState C 1 1:=⟨k,N⟩
    have hE:EntryStage E:=⟨hk,hrA,hrB,hBefore,hDataA,hDataB⟩
    rcases GeneralMultibrot.FullFiberSpecialized.ActualPrimitivePrincipalWithEndpointClosure.actual_principal_census_closed hd ha hb hCut E hOld.1 hOld.2 with hFin|hInf
    · obtain ⟨m,V,hV,hStep,hStop⟩:=hFin
      rcases hStop with hNo|hTrap
      · exact Or.inl ⟨C,hMain,bA,bB,α,β,hAQC,hBQC,hα,hβ,hαInf,hβInf,E,hE,hFailure,Or.inl ⟨m,V,hV,hStep,hNo⟩⟩
      · obtain ⟨r,hr,hMin,hOrb,P,hPA,hPB⟩:=hTrap
        let B:MixedState d hd a b:=⟨A.1*r,P.new⟩
        have hNext:MixedNext A B:=⟨r,hr,P.new,rfl,P.nestA,P.nestB,C,Or.inr ⟨E,hE,m,V,hV,hStep,hMin,hOrb,P,rfl⟩⟩
        have hPrim:MarkedPhysicalPrimitiveStep A B:=⟨r,hr,C,P,rfl,hFailure⟩
        obtain ⟨X,hX,hSub,hResidue⟩:=GeneralMultibrot.FullFiberSpecialized.ActualPrimitivePrefixResidue.actual_shared_primitive_residue_physical_cut hd ha hb hCut (V m) (by omega:0<r) hMin hOrb
        have hEvent:=phase_subset_dividing_of_portrait C hSub
        exact Or.inr ⟨B,⟨⟨hNext,Or.inl hPrim⟩,r,hr,rfl,A.1*((V m).1+1),A.1*C.q,
          Nat.mul_pos A.2.base.hn (by have:=C.hq;omega),X,hEvent,hResidue⟩,hPA,hPB⟩
    · exact Or.inl ⟨C,hMain,bA,bB,α,β,hAQC,hBQC,hα,hβ,hαInf,hβInf,E,hE,hFailure,Or.inr hInf⟩

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSIdentityDividingEndpointCensus

namespace GeneralMultibrot.FullFiberSpecialized.ActualAKLSIdentityDividingEndpointCensus
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDensity
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualSharedRelativeMixedEntryMarked
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualGlobalInitialTracked
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualGlobalMixedCensus
open GeneralMultibrot.ActualPrimitiveMixedDeepReturns GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedPhysicalStageTowerMarked
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualSharedRelativeMixedEntryResidues
open GeneralMultibrot.ActualPrimitivePrefixResidue GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualMarkedMixedDividingCensus GeneralMultibrot.ActualAKLSSharedNormalizedCharts
open GeneralMultibrot.ActualAKLSPeriodOneIdentity
open GeneralMultibrot.ActualAKLSIdentityDividingCensus
open GeneralMultibrot.ActualPrimitivePrincipalWithEndpointClosure
open GeneralMultibrot.ActualPeriodicLandingClosureInvariant
open GeneralMultibrot.ActualSharedRelativeMixedEntryResiduesClosed
open GeneralMultibrot.ActualSatelliteStepPeriodicEndpoint
open GeneralMultibrot.ActualAKLSIdentityDividingEndpointCensus
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 2800000

/- Exact original declaration: GeneralMultibrot.ActualAKLSIdentityDividingEndpointCensus.actual_identity_normalized_endpoint_global_census -/
theorem actual_identity_normalized_endpoint_global_census {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b):
    ∃V:ℕ→MixedState d hd a b,
      (V 0).1=1∧littleFill (V 0).2.base.left.L=filledJuliaSet d a∧
      littleFill (V 0).2.base.right.L=filledJuliaSet d b∧
      (∀i:ℕ,EndpointPair (V i))∧
      ((∃m:ℕ,(∀i < m,DividingMixedNext (V i) (V (i+1)))∧IdentityNormalizedMarkedMixedStop (V m))∨
        ((∀i:ℕ,DividingMixedNext (V i) (V (i+1)))∧∀i:ℕ,2^i≤(V i).1)):=by
  classical
  obtain ⟨S0,hA,hB⟩:=actual_global_strong_initial hd ha hb
  let A0:MixedState d hd a b:=⟨1,S0⟩
  let State:= {A:MixedState d hd a b // EndpointPair A}
  let A0':State:=⟨A0,⟨hA.symm ▸ actual_global_periodic_landing_closed hd ha.1,
    hB.symm ▸ actual_global_periodic_landing_closed hd hb.1⟩⟩
  let next(A:State):State:=
    if h:IdentityNormalizedMarkedMixedStop A.1 then A else
      let B:=Classical.choose ((GeneralMultibrot.FullFiberSpecialized.ActualAKLSIdentityDividingEndpointCensus.actual_identity_normalized_endpoint_mixed_dividing_stop_or_next hd ha hb hCut A.1 A.2).resolve_left h)
      ⟨B,(Classical.choose_spec ((GeneralMultibrot.FullFiberSpecialized.ActualAKLSIdentityDividingEndpointCensus.actual_identity_normalized_endpoint_mixed_dividing_stop_or_next hd ha hb hCut A.1 A.2).resolve_left h)).2⟩
  let W:ℕ→State:=fun i=>next^[i] A0'
  let V:ℕ→MixedState d hd a b:=fun i=>(W i).1
  have hV0:V 0=A0:=rfl
  have hStep(i:ℕ)(h:¬IdentityNormalizedMarkedMixedStop (V i)):DividingMixedNext (V i) (V (i+1)):=by
    have he:W (i+1)=next (W i):=by simp only [W,iterate_succ_apply']
    change DividingMixedNext (W i).1 (W (i+1)).1
    rw [he]
    change ¬IdentityNormalizedMarkedMixedStop (W i).1 at h
    simpa only [next,dite_eq_right h] using
      (Classical.choose_spec ((GeneralMultibrot.FullFiberSpecialized.ActualAKLSIdentityDividingEndpointCensus.actual_identity_normalized_endpoint_mixed_dividing_stop_or_next hd ha hb hCut (W i).1 (W i).2).resolve_left h)).1
  refine ⟨V,by rw [hV0],hA,hB,fun i=>(W i).2,?_⟩
  by_cases h:∃i:ℕ,IdentityNormalizedMarkedMixedStop (V i)
  · let m:=Nat.find h
    exact Or.inl ⟨m,fun i hi=>hStep i (fun he=>(not_le_of_gt hi) (Nat.find_min' h he)),Nat.find_spec h⟩
  · have hN(i:ℕ):DividingMixedNext (V i) (V (i+1)):=hStep i (fun e=>h ⟨i,e⟩)
    refine Or.inr ⟨hN,?_⟩
    intro i
    induction i with
    | zero=>simp [hV0,A0]
    | succ i ih=>
      have he:2*(V i).1≤(V (i+1)).1:=(actual_mixed_step_period_and_nest (hN i).1.1).1
      rw [pow_succ,Nat.mul_comm]
      exact (Nat.mul_le_mul_left 2 ih).trans he

end GeneralMultibrot.FullFiberSpecialized.ActualAKLSIdentityDividingEndpointCensus

namespace GeneralMultibrot.FullFiberSpecialized.ActualPrimitiveTrackedCopyFromEndpointClosure
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualAKLSGlobalHybridChart GeneralMultibrot.ActualHybridPeriodicAccess
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualPrimitiveFixedRootSeed GeneralMultibrot.ActualPrimitiveTrackedPeriodicMajor
open GeneralMultibrot.ActualPrimitiveRegularRootCoverage GeneralMultibrot.ActualPrimitivePhaseAngledCycle
open GeneralMultibrot.ActualPrimitivePhaseFamilyInfinite GeneralMultibrot.ActualPrimitiveClosedAngleGapCollapse
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualPeriodicLandingClosureInvariant GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.ActualPrimitiveTrackedCopyFromEndpointClosure
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 3500000

/- Exact original declaration: GeneralMultibrot.ActualPrimitiveTrackedCopyFromEndpointClosure.actual_primitive_tracked_common_copy_from_endpoint_closure -/
theorem actual_primitive_tracked_common_copy_from_endpoint_closure {d p:ℕ}
    (hd:2≤d)(hp:2≤p)(E:ExteriorData d)(hE:∀z,E.chart z=parameterPhi d hd z)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)(T:TrackedReturn d hd a p)
    (hDis:∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d a)^[i] ''littleFill T.L)
      ((criticalIter d a)^[j] ''littleFill T.L))
    (hClosed:PeriodicLandingClosed hd a (littleFill T.L)):
    Nonempty (ActualRecognizedTrackedPrimitiveCopy (p:=p) hd a b):=by
  classical
  have hp0:0<p:=by omega
  obtain ⟨C,μ,α,hQC,hα,hInf⟩:=actual_global_normalized_model_chart_exists hd hp0 ha T
  have hJ:IsHomeomorph C.J:=hQC.1.1
  obtain ⟨x,hx,u,v,hu,hv,hup,hvp,huL,hvL,hvLim⟩:=
    actual_primitive_fixed_root_seed hd hp ha T C hJ hDis
  have hRoots:=actual_regular_intrinsic_root_cover hd hp0 ha T C hx hu hv hup hvp huL hvL hvLim
  let S:=actualEventualAnglesAt (c:=a) hd (littleFill T.L)
  have hInfinite:S.Infinite:=actual_root_coverage_infinite hd hv
    (R:=fun r t=>globalPhi d hd C.a (C.J (rayPt (fun q=>globalChi d hd q.1 q.2) a r t)))
    (fun m z hz=>by obtain ⟨r,hr,_,hR⟩:=hRoots m z hz;exact ⟨r,hr,hR⟩)
  obtain ⟨A,B,G,hB1,hAP,hBP⟩:=actual_tracked_primitive_periodic_major hd hp ha.1 T hDis hInfinite
  obtain ⟨z,hzP,hzJ,hAL⟩:=periodic_ray_lands hd (globalChart d hd) ha.1
    (norm_phaseAngle A) hp0 hAP
  obtain ⟨w,hwP,hwJ,hBL⟩:=periodic_ray_lands hd (globalChart d hd) ha.1
    (norm_phaseAngle B) hp0 hBP
  have hz:z∈littleFill T.L:=hClosed hp0 hzP (E:=S)
    (fun _ hv=>hv.1) (fun _ hv=>hv.2.2) G.left hAL
  have hw:w∈littleFill T.L:=hClosed hp0 hwP (E:=S)
    (fun _ hv=>hv.1) (fun _ hv=>hv.2.2) G.right hBL
  obtain ⟨uA,huA,huAP,huALim,huAL⟩:=hybrid_periodic_ray_transfer (m:=1) hd hp0 one_pos
    ha.1 C.ha.1 T.L C.Jc C.Ji C.Vo C.KV C.VU C.Conj C.Img hz
    (norm_phaseAngle A) (by simpa only[Nat.mul_one] using hAP) hAL
  obtain ⟨uB,huB,huBP,huBLim,huBL⟩:=hybrid_periodic_ray_transfer (m:=1) hd hp0 one_pos
    ha.1 C.ha.1 T.L C.Jc C.Ji C.Vo C.KV C.VU C.Conj C.Img hw
    (norm_phaseAngle B) (by simpa only[Nat.mul_one] using hBP) hBL
  have hEqual:uA=uB:=actual_primitive_gap_end_phases_equal hd ha.1 C.ha.1
    (tracked_fill_subset_global hp0 T) hJ C.Img hα hInf G.lt hB1 huA huB hv huALim huBLim
    (Ω:=S) (fun s hs hsS=>G.empty s hs (subset_closure hsS)) hRoots
  have hzEq:z=w:=by
    apply hJ.injective
    rw[hEqual] at huAL
    exact tendsto_nhds_unique huAL huBL
  have hzp:ExactPeriodicPoint d a z p:=by
    let f:=criticalIter d a
    have hFix:IsPeriodicPt f p z:=hzP
    let m:=minimalPeriod f z
    have hm0:0<m:=hFix.minimalPeriod_pos hp0
    have hmle:m≤p:=hFix.minimalPeriod_le hp0
    have hmFix:f^[m] z=z:=isPeriodicPt_minimalPeriod f z
    refine ⟨hp0,le_antisymm hmle ?_⟩
    by_contra! h
    have hZ:z∈f^[0] ''littleFill T.L:=by simpa using hz
    exact disjoint_left.1 (hDis 0 hp0 m h hm0.ne) hZ ⟨z,hz,hmFix⟩
  have hA:A∈landingAngles d hd a z:=hAL
  have hB:B∈landingAngles d hd a z:=hzEq.symm ▸ hBL
  exact GeneralMultibrot.FullFiberSpecialized.ActualPrimitiveRecognizedTrackedCopy.actual_recognized_tracked_primitive_copy hd hp E hE ha hb hCut T hz hzp hA hB
    (phaseAngle_ne_of_strict_turn G.lt hB1) hAP

end GeneralMultibrot.FullFiberSpecialized.ActualPrimitiveTrackedCopyFromEndpointClosure

namespace GeneralMultibrot.FullFiberSpecialized.ActualPrimitiveStandaloneEndpointRigidity
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualGlobalMixedCensus
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualMarkedMixedDividingCensus
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPrimitivePhaseAngledCycle
open GeneralMultibrot.ActualPrimitiveCommonCenterCopyRigidity
open GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.PreperiodicParameterLanding (canonicalExteriorData canonicalExteriorData_eq)
open GeneralMultibrot.ActualPrimitiveTrackedCopyFromEndpointClosure
open GeneralMultibrot.ActualPeriodicLandingClosureInvariant
open GeneralMultibrot.ActualPrimitiveStandaloneEndpointRigidity
open GeneralMultibrot.FullFiberCanonicalPair
set_option maxHeartbeats 5000000

/- Exact original declaration: GeneralMultibrot.ActualPrimitiveStandaloneEndpointRigidity.actual_marked_primitive_pair_rigid_from_left_endpoint_closure -/
theorem actual_marked_primitive_pair_rigid_from_left_endpoint_closure {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b)
    (V:ℕ→MixedState d hd a b)
    (hEndpoint:∀i,PeriodicLandingClosed hd a (littleFill (V i).2.base.left.L))
    (hNext:∀i,DividingMixedNext (V i) (V (i+1)))
    (hMany:∀N:ℕ,∃i≥N,MarkedPhysicalPrimitiveStep (V i) (V (i+1))):a=b:=by
  classical
  obtain ⟨P⟩:=actual_marked_primitive_subsequence V ha hb hNext hMany
  let p:ℕ→ℕ:=fun k=>(V (P.i k+1)).1
  have hp:StrictMono p:=P.perMono
  have hp2(k:ℕ):2≤p k:=by
    change 2≤(V (P.i k+1)).1
    rw[(P.witness k).child]
    change 2≤(V (P.i k)).1*(P.witness k).s
    exact (P.witness k).hs.trans (Nat.le_mul_of_pos_left _ (V (P.i k)).2.base.hn)
  let E:=canonicalExteriorData d hd
  have hE:=canonicalExteriorData_eq d hd
  have hCopy(k:ℕ):Nonempty (RecognizedCommonPrimitiveCopy hd (p k) a b):=by
    let T:TrackedReturn d hd a (p k):=(V (P.i k+1)).2.base.left
    have hDis:∀i<p k,∀j<p k,i≠j→Disjoint ((criticalIter d a)^[i] ''littleFill T.L)
        ((criticalIter d a)^[j] ''littleFill T.L):=P.allA k
    obtain ⟨C⟩:=GeneralMultibrot.FullFiberSpecialized.ActualPrimitiveTrackedCopyFromEndpointClosure.actual_primitive_tracked_common_copy_from_endpoint_closure hd (hp2 k) E hE
      ha hb hCut T hDis (hEndpoint (P.i k+1))
    exact ⟨⟨C.center,C.centerExact,C.W,C.hA,C.hB⟩⟩
  exact actual_deep_rigidity_from_recognized_primitive_copies hd hp hp2 (fun k=>Classical.choice (hCopy k))

end GeneralMultibrot.FullFiberSpecialized.ActualPrimitiveStandaloneEndpointRigidity

namespace GeneralMultibrot.FullFiberSpecialized.ActualPrimitiveStandaloneActualGeneratorRigidity
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualMarkedMixedDividingCensus
open GeneralMultibrot.ActualAKLSIdentityDividingEndpointCensus
open GeneralMultibrot.ActualAKLSIdentityDividingCensus
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualPrimitiveStandaloneEndpointRigidity
open GeneralMultibrot.ActualPrimitiveStandaloneActualGeneratorRigidity
open GeneralMultibrot.FullFiberCanonicalPair


/- Exact original declaration: GeneralMultibrot.ActualPrimitiveStandaloneActualGeneratorRigidity.actual_generator_stop_or_finite_primitive_or_rigid -/
theorem actual_generator_stop_or_finite_primitive_or_rigid {d : ℕ}(hd : 2 ≤ d)
    {a b : ℂ}(ha : a∈RepellingInfinite d)(hb : b∈RepellingInfinite d)
    (hCut : GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b) :
    ∃V:ℕ→MixedState d hd a b,
      (V 0).1=1∧littleFill (V 0).2.base.left.L=filledJuliaSet d a∧
      littleFill (V 0).2.base.right.L=filledJuliaSet d b∧
      (∀i,EndpointPair (V i))∧
      ((∃m:ℕ,(∀i<m,DividingMixedNext (V i) (V (i+1)))∧IdentityNormalizedMarkedMixedStop (V m))∨
        ((∀i:ℕ,DividingMixedNext (V i) (V (i+1)))∧
          (∀i:ℕ,2^i≤(V i).1)∧
          ((∃N:ℕ,∀i≥N,¬MarkedPhysicalPrimitiveStep (V i) (V (i+1)))∨a=b))) := by
  classical
  obtain ⟨V,hV,hA,hB,hEndpoint,hCase⟩:=GeneralMultibrot.FullFiberSpecialized.ActualAKLSIdentityDividingEndpointCensus.actual_identity_normalized_endpoint_global_census hd ha hb hCut
  refine ⟨V,hV,hA,hB,hEndpoint,?_⟩
  rcases hCase with hStop|⟨hNext,hGrowth⟩
  · exact Or.inl hStop
  · refine Or.inr ⟨hNext,hGrowth,?_⟩
    by_cases hMany : ∀N:ℕ,∃i≥N,MarkedPhysicalPrimitiveStep (V i) (V (i+1))
    · exact Or.inr (GeneralMultibrot.FullFiberSpecialized.ActualPrimitiveStandaloneEndpointRigidity.actual_marked_primitive_pair_rigid_from_left_endpoint_closure hd ha hb hCut V
        (fun i=>(hEndpoint i).1) hNext hMany)
    · exact Or.inl (by push_neg at hMany; exact hMany)

end GeneralMultibrot.FullFiberSpecialized.ActualPrimitiveStandaloneActualGeneratorRigidity

namespace GeneralMultibrot.FullFiberSpecialized.BoundaryRigidity
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualRepellingBoundaryPairReduction GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualMarkedMixedPhysicalTower
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualSharedRelativeMixedEntryMarked GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualMarkedMixedDividingCensus GeneralMultibrot.ActualFinitePrefixParameterRigidity
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualUnboundedTailCopyShrinkage GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDensity
open GeneralMultibrot.ActualAKLSIdentityDividingCensus
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualAKLSRecurrentOriginalPlane
open GeneralMultibrot.ActualPrimitiveStandaloneActualGeneratorRigidity
open GeneralMultibrot.FullFiberCanonicalPair

theorem actual_boundary_repelling_pair_rigidity {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (haB:a∈frontier (multibrotSet d))(hbB:b∈frontier (multibrotSet d))
    (hCut:GeneralMultibrot.FullFiberCanonicalPair.CanonicalPairEquivalent d a b):a=b:=by
  let E:=canonicalExteriorData d hd
  have hE:=canonicalExteriorData_eq d hd
  obtain ⟨V,hV,hA,hB,hEndpoint,hCase⟩:=
    GeneralMultibrot.FullFiberSpecialized.ActualPrimitiveStandaloneActualGeneratorRigidity.actual_generator_stop_or_finite_primitive_or_rigid hd ha hb hCut
  rcases hCase with ⟨m,hStep,hStop⟩|⟨hNext,hGrowth,hTail⟩
  · obtain ⟨C,hMain,bA,bB,α,β,hAQ,hBQ,hα,hβ,hαInf,hβInf,T,hEntry,hTest,hStop⟩:=hStop
    rcases hStop with ⟨j,W,hW,hWNext,hNo⟩|⟨W,hW,hWNext,hG⟩
    · exact GeneralMultibrot.FullFiberSpecialized.ActualFinitePrefixParameterRigidity.actual_finite_prefix_terminal_nonreturn_pair_eq hd E hE ha hb hCut V hV m hStep (W j) one_pos hNo
    · exact GeneralMultibrot.FullFiberSpecialized.ActualAKLSRecurrentOriginalPlane.actual_recurrent_principal_original_parameter_rigidity hd ha hb haB hbB hCut V hV hA hB m hStep C hMain
        bA bB α β hAQ hBQ hα hβ hαInf hβInf T hEntry hTest W hW hWNext hG
  · rcases hTail with ⟨N₀,hFinite⟩|hRigid
    · rcases GeneralMultibrot.FullFiberSpecialized.ActualB13MixedTailRetainsPrimitiveWitness.actual_marked_mixed_infinite_marked_primitive_or_exact_raw_physical_tower hd E hE ha hb hCut V
        (fun i=>(hNext i).1) hGrowth with ⟨hMany,hDA,hDB⟩|⟨N,T,hRaw,hPer,hFillA,hFillB⟩
      · obtain ⟨n,hn,hPrim⟩:=hMany N₀
        exact False.elim (hFinite n hn hPrim)
      · by_cases hUnbounded:∀B:ℕ,∃j:ℕ,B<T.q j
        · have hSingleton:=actual_unbounded_satellite_tower_singleton hd T hUnbounded
          have hbIn:b∈⋂i:ℕ,(T.stage i).S.copy:=mem_iInter.2 T.member_right
          rw[hSingleton,mem_singleton_iff] at hbIn
          exact hbIn.symm
        · push Not at hUnbounded
          exact GeneralMultibrot.FullFiberSpecialized.ActualH4BalancedRawTailDirectRigidity.actual_bounded_exact_raw_tail_rigidity_from_balanced_only hd ha hb haB hCut V N T
            hRaw hPer hFillA hFillB hUnbounded
    · exact hRigid

end GeneralMultibrot.FullFiberSpecialized.BoundaryRigidity
