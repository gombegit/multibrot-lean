/-
A compact height-one genuine co-landing pair and equipotential
separate filled points exactly when the two points are on opposite
physical open sides of the full ray pair.
-/
module
public import GeneralMultibrot.ActualCompactRayGraphPairCriterion
public import GeneralMultibrot.ActualCommonMarkedSectorTransfer

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualCompactRayGraphPairCriterion GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness GeneralMultibrot.RepellingRayGraph
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualRawSectorTarget
namespace GeneralMultibrot.ActualCompactPairSide
set_option maxHeartbeats 3000000

theorem pairCompact_eq_canonicalGraph {d:ℕ} (hd:2≤d) {c x:ℂ} (hc:c∈multibrotSet d)
    {A B:ℝ} (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x):
    pairCompact hd c (phaseAngle A) (phaseAngle B) x=
      canonicalGraph (fun p=>globalChi d hd p.1 p.2) (pairPhases A B) c:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  have hLand(i:Fin 2):Tendsto (rayPt χ c (pairPhases A B i)) (𝓝[>] 0) (𝓝 x):=by
    rcases fin_two_cases i with rfl|rfl
    · have he:Tendsto (rayPt χ c (phaseAngle A)) (𝓝[>] 0) (𝓝 x):=hA
      simpa [pairPhases] using he
    · have he:Tendsto (rayPt χ c (phaseAngle B)) (𝓝[>] 0) (𝓝 x):=hB
      simpa [pairPhases] using he
  have hNorm(i:Fin 2):‖pairPhases A B i‖=1:=by
    rcases fin_two_cases i with rfl|rfl <;> simp [pairPhases,norm_phaseAngle]
  ext w
  constructor
  · rintro (hwR|hwA|hwB)
    · obtain ⟨v,hv,he⟩:=exists_actual_ray_of_positive_green hd hc (by rw [hwR];norm_num)
      rw [hwR] at he
      exact ⟨Sum.inl ⟨v,by simpa [mem_sphere,dist_zero_right] using hv⟩,he⟩
    · obtain ⟨t,ht,he⟩:=hwA
      let i:Fin 2:=0
      have hR:=landingPoint_eq (hLand i)
      refine ⟨Sum.inr (i,⟨t,ht⟩),?_⟩
      by_cases ht0:t=0
      · subst t
        simp [canonicalGraphPoint,hR,extendLanding] at he ⊢
        exact hR.trans he
      · have htP:0<t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
        simpa [canonicalGraphPoint,extendLanding,i,pairPhases,htP,ht0] using he
    · obtain ⟨t,ht,he⟩:=hwB
      let i:Fin 2:=1
      have hR:=landingPoint_eq (hLand i)
      refine ⟨Sum.inr (i,⟨t,ht⟩),?_⟩
      by_cases ht0:t=0
      · subst t
        simp [canonicalGraphPoint,hR,extendLanding] at he ⊢
        exact hR.trans he
      · have htP:0<t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
        simpa [canonicalGraphPoint,extendLanding,i,pairPhases,htP,ht0] using he
  · rintro ⟨i,rfl⟩
    cases i with
    | inl v=>
      left
      exact ray_green hd (globalChart d hd) hc (by simpa [mem_sphere,dist_zero_right] using v.2) one_pos
    | inr it=>
      obtain ⟨i,t⟩:=it
      have hR:=landingPoint_eq (hLand i)
      have ht:0≤(t:ℝ):=t.2.1
      rcases fin_two_cases i with rfl|rfl
      · right;left
        refine ⟨t,t.2,?_⟩
        by_cases h:(t:ℝ)=0
        · simp [canonicalGraphPoint,extendLanding,h]
          exact hR.symm
        · have hp:0<(t:ℝ):=lt_of_le_of_ne ht (Ne.symm h)
          simp [canonicalGraphPoint,extendLanding,h,hp,pairPhases]
      · right;right
        refine ⟨t,t.2,?_⟩
        by_cases h:(t:ℝ)=0
        · simp [canonicalGraphPoint,extendLanding,h]
          exact hR.symm
        · have hp:0<(t:ℝ):=lt_of_le_of_ne ht (Ne.symm h)
          simp [canonicalGraphPoint,extendLanding,h,hp,pairPhases]

theorem actual_compact_pair_same_side_iff {d:ℕ} (hd:2≤d) {c x z w:ℂ} (hc:c∈multibrotSet d)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    (hz:z∈filledJuliaSet d c) (hw:w∈filledJuliaSet d c) (hzx:z≠x) (hwx:w≠x):
    w∈connectedComponentIn (pairCompact hd c (phaseAngle A) (phaseAngle B) x)ᶜ z↔
      (z∈gapSector hd c x A B↔w∈gapSector hd c x A B):=by
  let D:=pairCompact hd c (phaseAngle A) (phaseAngle B) x
  let U:=gapSector hd c x A B
  let W:=gapSector hd c x B (A+1)
  let G:=actualClosedRay hd c A x∪actualClosedRay hd c B x
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hPart:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hOppEq:=opposite_sector_eq hd c x A B
  have hW (v:ℂ)(hv:v∈filledJuliaSet d c)(hvx:v≠x):v∈W↔v∉U:=by
    change v∈gapSector hd c x B (A+1)↔v∉gapSector hd c x A B
    rw [hOppEq]
    have hvG:v∈Gᶜ:=by
      intro h
      have he:v∈({x}:Set ℂ):=hLine.2 ▸ (⟨hv,h⟩ : v∈filledJuliaSet d c∩G)
      exact hvx he
    constructor
    · intro hV h
      exact disjoint_left.1 hPart.2.2.1 h hV
    · intro h
      have e:v∈U∪connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2)):=hPart.2.2.2.1.symm ▸ hvG
      exact e.resolve_left h
  have hUV(v:ℂ)(hv:v∈filledJuliaSet d c):v∈sectorBelow hd c A B 1 x↔v∈U:=by
    exact ⟨fun h=>h.1,fun h=>⟨h,by change greenPotential d c v<1;rw [greenPotential_zero_of_mem_filled hd hv];norm_num⟩⟩
  have hWV(v:ℂ)(hv:v∈filledJuliaSet d c):v∈sectorBelow hd c B (A+1) 1 x↔v∈W:=by
    exact ⟨fun h=>h.1,fun h=>⟨h,by change greenPotential d c v<1;rw [greenPotential_zero_of_mem_filled hd hv];norm_num⟩⟩
  have hDU:connectedComponentIn Dᶜ (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle ((A+B)/2)) (1/2))=
      sectorBelow hd c A B 1 x:=by
    rw [show D=canonicalGraph _ (pairPhases A B) c from pairCompact_eq_canonicalGraph hd hc hA hB]
    exact actual_two_ray_canonical_piece_eq_sector hd hc hAB hB1 hA hB
  have hA1:A+1∈landingAngles d hd c x:=by simpa using landingAngles_add_int hA 1
  have hPhase:phaseAngle (A+1)=phaseAngle A:=by simpa using phaseAngle_add_int A 1
  have hDP:D=pairCompact hd c (phaseAngle B) (phaseAngle (A+1)) x:=by
    dsimp [D,pairCompact];rw [hPhase,union_comm (stub hd c (phaseAngle A) x)]
  have hDW:connectedComponentIn Dᶜ (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle ((B+(A+1))/2)) (1/2))=
      sectorBelow hd c B (A+1) 1 x:=by
    rw [hDP,pairCompact_eq_canonicalGraph hd hc hB hA1]
    exact actual_two_ray_canonical_piece_eq_sector hd hc hB1 (by linarith) hB hA1
  by_cases hzU:z∈U
  · have hzV:z∈sectorBelow hd c A B 1 x:=(hUV z hz).2 hzU
    have hzCmp:z∈_:=hDU.symm ▸ hzV
    have he:connectedComponentIn Dᶜ z=sectorBelow hd c A B 1 x:=
      (connectedComponentIn_eq hzCmp).symm.trans hDU
    rw [he,hUV w hw]
    tauto
  · have hzW:z∈W:=(hW z hz hzx).2 hzU
    have hzV:z∈sectorBelow hd c B (A+1) 1 x:=(hWV z hz).2 hzW
    have hzCmp:z∈_:=hDW.symm ▸ hzV
    have he:connectedComponentIn Dᶜ z=sectorBelow hd c B (A+1) 1 x:=
      (connectedComponentIn_eq hzCmp).symm.trans hDW
    rw [he,hWV w hw,hW w hw hwx]
    tauto

end GeneralMultibrot.ActualCompactPairSide
