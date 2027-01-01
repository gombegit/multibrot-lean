/-
Two points of the old little fill lie on the same side of a true
physical co-landing pair iff their intrinsic images lie on the same
side of the corresponding model co-landing pair. This invariant
does not require choosing a common intrinsic orientation.
-/
module
public import GeneralMultibrot.ActualCommonIntrinsicPreimageAccess
public import GeneralMultibrot.ActualHybridSectorCorrespondence
public import GeneralMultibrot.ActualHybridSideNoncollapseConverse

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualHybridSectorCorrespondence GeneralMultibrot.ActualHybridSideNoncollapseConverse
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualFixedSectorComplements
namespace GeneralMultibrot.ActualIntrinsicSameSide
set_option maxHeartbeats 3000000

theorem actual_intrinsic_same_side_iff {d n:ℕ} (hd:2≤d) (hn:0<n) {c x z w:ℂ}
    (hc:c∈RepellingInfinite d) (T:TrackedReturn d hd c n) (C:ModelChart T)
    (hx:x∈littleFill T.L) (hz:z∈littleFill T.L) (hw:w∈littleFill T.L)
    (hzx:z≠x) (hwx:w≠x)
    {A B P Q:ℝ} (hAB:A<B) (hB1:B<A+1) (hPQ:P<Q) (hQ1:Q<P+1)
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    (hP:P∈landingAngles d hd C.a (C.J x)) (hQ:Q∈landingAngles d hd C.a (C.J x))
    (hAP:Tendsto (fun t=>globalPhi d hd C.a (C.J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle P)))
    (hBQ:Tendsto (fun t=>globalPhi d hd C.a (C.J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle Q))) :
    (z∈gapSector hd c x A B↔w∈gapSector hd c x A B)↔
      (C.J z∈gapSector hd C.a (C.J x) P Q↔C.J w∈gapSector hd C.a (C.J x) P Q):=by
  let K:=littleFill T.L
  let J:=C.J
  have hKVL:K⊆T.L.V:=(littleFill_subset_U T.L).trans (subset_closure.trans T.L.closureIn)
  have hKG:=tracked_fill_subset_global hn T
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hPL:Tendsto (fun t=>physicalStrip hd C.a (t,P)) (𝓝[>] 0) (𝓝 (J x)):=by
    simp only [physicalStrip_eq_angle_ray];exact hP
  have hQL:Tendsto (fun t=>physicalStrip hd C.a (t,Q)) (𝓝[>] 0) (𝓝 (J x)):=by
    simp only [physicalStrip_eq_angle_ray];exact hQ
  have hNe:=phaseAngle_ne_of_strict_turn hPQ hQ1
  have hSides:=actual_distinct_intrinsic_phases_two_sides hd hc.1 C.ha.1 hAB hB1 hAL hBL
    (littleFill_isCompact T.L) hx hKG T.L.Vopen hKVL C.Jc C.Ji C.OpenJ C.Img
    (norm_phaseAngle P) (norm_phaseAngle Q) hNe hAP hBQ
  have h:=actual_hybrid_sector_correspondence hd hc.1 C.ha.1 hAB hB1 hPQ hQ1 hAL hBL
    (littleFill_isCompact T.L) hx hKG T.L.Vopen hKVL C.Jc C.Ji C.OpenJ C.Img hPL hQL hAP hBQ hSides
  let U:=gapSector hd c x A B
  let V:=gapSector hd c x B (A+1)
  let S:=gapSector hd C.a (J x) P Q
  let W:=gapSector hd C.a (J x) Q (P+1)
  have hU:=actual_closed_pair_line hd hc.1 hAL hBL
  have hOpp:=dynamical_ray_pair_two_components hd hc.1 hAB hB1 hAL hBL
  have hOppEq:=opposite_sector_eq hd c x A B
  have hm(o:ℂ)(ho:o∈K)(hox:o≠x):
      o∈V↔o∉U:=by
    change o∈gapSector hd c x B (A+1)↔o∉gapSector hd c x A B
    rw [hOppEq]
    have hOff:o∉actualClosedRay hd c A x∪actualClosedRay hd c B x:=by
      intro hG
      have he:o∈({x}:Set ℂ):=hU.2 ▸ (⟨hKG ho,hG⟩ : o∈filledJuliaSet d c∩(actualClosedRay hd c A x∪actualClosedRay hd c B x))
      exact hox he
    constructor
    · intro hV h
      exact disjoint_left.1 hOpp.2.2.1 h hV
    · intro h
      have hOff':o∈(actualClosedRay hd c A x∪actualClosedRay hd c B x)ᶜ:=hOff
      have hCov:o∈gapSector hd c x A B∪connectedComponentIn
          (actualClosedRay hd c A x∪actualClosedRay hd c B x)ᶜ (physicalStrip hd c (1,(B+A+1)/2)) :=
        hOpp.2.2.2.1.symm ▸ hOff'
      exact hCov.resolve_left h
  have hOppEq' := opposite_sector_eq hd C.a (J x) P Q
  have hE:
    (J '' (K∩U)=filledJuliaSet d C.a∩S ∧ J '' (K∩V)=filledJuliaSet d C.a∩W)∨
    (J '' (K∩U)=filledJuliaSet d C.a∩W ∧ J '' (K∩V)=filledJuliaSet d C.a∩S):=by
    dsimp only [U,V,S,W] at *
    rw [hOppEq,hOppEq'] 
    exact h
  have hPull {D E:Set ℂ}(hEq:J '' (K∩D)=filledJuliaSet d C.a∩E) {o:ℂ}(ho:o∈K):
      o∈D↔J o∈E:=by
    constructor
    · intro hoD
      exact (show J o∈filledJuliaSet d C.a∩E from hEq ▸ mem_image_of_mem J ⟨ho,hoD⟩).2
    · intro hE
      have hK':J o∈filledJuliaSet d C.a:=C.Img ▸ mem_image_of_mem J ho
      have hO:J o∈J '' (K∩D):=hEq.symm ▸ (⟨hK',hE⟩ : J o∈filledJuliaSet d C.a∩E)
      obtain ⟨p,hp,he⟩:=hO
      exact C.Ji (hKVL hp.1) (hKVL ho) he ▸ hp.2
  change (z∈U↔w∈U)↔(J z∈S↔J w∈S)
  rcases hE with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [←hPull h1 hz,←hPull h1 hw]
  · rw [←hPull h2 hz,←hPull h2 hw,hm z hz hzx,hm w hw hwx]
    tauto

end GeneralMultibrot.ActualIntrinsicSameSide
