/-
Actual full preimage finite phase puzzle and canonical narrow sector.
Degree dependence belongs solely in the real scale d^n and the full
pulled phase set; no binary four-ray description.
-/
module
public import GeneralMultibrot.ActualNarrowSampleComponent
public import GeneralMultibrot.ActualCommonYoccozItinerary
public import GeneralMultibrot.ActualCriticalPairPuzzleItinerary

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowSampleComponent
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualCommonMarkedSectorTransfer GeneralMultibrot.ActualCommonYoccozItinerary
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualPuzzleHeightIndependence GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualFiniteCutCriticalItinerary
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.RepellingRayGraph GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNarrowPuzzleRegion
set_option maxHeartbeats 2000000

def narrowPhases (d n:ℕ)(A B:ℝ):Set ℂ:=
  pulledPhases d n {phaseAngle A,phaseAngle B}

def narrowSample {d:ℕ}(hd:2≤d)(c:ℂ)(n:ℕ)(A B:ℝ):ℂ:=
  physicalStrip hd c (1/(2*(d:ℝ)^n),narrowAngle d n A B)

def narrowPuzzle {d:ℕ}(hd:2≤d)(c:ℂ)(n:ℕ)(A B:ℝ):Set ℂ:=
  connectedComponentIn (puzzleRegion hd c (narrowPhases d n A B) (1/(d:ℝ)^n))
    (narrowSample hd c n A B)

theorem pair_complete_ray_set {d:ℕ}(hd:2≤d){c q:ℂ}
    {A B:ℝ}(hA:A∈landingAngles d hd c q)(hB:B∈landingAngles d hd c q):
    completeRaySet hd c {phaseAngle A,phaseAngle B}
      =actualClosedRay hd c A q∪actualClosedRay hd c B q:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  have hL:∀v∈({phaseAngle A,phaseAngle B}:Set ℂ),
      ∃w:ℂ,Tendsto (rayPt χ c v) (𝓝[>] 0) (𝓝 w):=by
    intro v hv
    rcases mem_insert_iff.1 hv with rfl|hv
    · exact ⟨q,hA⟩
    · rw [mem_singleton_iff] at hv;subst v;exact ⟨q,hB⟩
  rw [completeRaySet_eq_biUnion hd hL]
  change (⋃ v∈({phaseAngle A,phaseAngle B}:Set ℂ),closedRay χ c v (landingPoint χ c v))=_
  rw [closedRay_phase_eq,closedRay_phase_eq]
  have hAr:Tendsto (rayPt χ c (phaseAngle A)) (𝓝[>] 0) (𝓝 q):=hA
  have hBr:Tendsto (rayPt χ c (phaseAngle B)) (𝓝[>] 0) (𝓝 q):=hB
  have hAe:landingPoint χ c (phaseAngle A)=q:=landingPoint_eq hAr
  have hBe:landingPoint χ c (phaseAngle B)=q:=landingPoint_eq hBr
  ext z
  constructor
  · rintro hz
    obtain ⟨v,hv,hz⟩:=mem_iUnion₂.1 hz
    rcases mem_insert_iff.1 hv with rfl|hv
    · exact Or.inl (by simpa only [hAe] using hz)
    · rw [mem_singleton_iff] at hv;subst v
      exact Or.inr (by simpa only [hBe] using hz)
  · rintro (hz|hz)
    · exact mem_iUnion₂.2 ⟨phaseAngle A,mem_insert _ _,by simpa only [hAe] using hz⟩
    · exact mem_iUnion₂.2 ⟨phaseAngle B,mem_insert_of_mem _ (mem_singleton _),by simpa only [hBe] using hz⟩

theorem target_sector_is_full_pair_component {d:ℕ}(hd:2≤d){c q:ℂ}(hc:c∈multibrotSet d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c q)(hB:B∈landingAngles d hd c q):
    sectorBelow hd c A B 1 q=connectedComponentIn
      (puzzleRegion hd c {phaseAngle A,phaseAngle B} 1)
      (physicalStrip hd c (1/2,(A+B)/2)):=by
  let G:=actualClosedRay hd c A q∪actualClosedRay hd c B q
  let z:=physicalStrip hd c (1/2,(A+B)/2)
  let S:=sectorBelow hd c A B 1 q
  let R:=puzzleRegion hd c {phaseAngle A,phaseAngle B} 1
  have hR:R={w|greenPotential d c w<1}\G:=by dsimp [R,G,puzzleRegion];rw [pair_complete_ray_set hd hA hB]
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨_,_,_,_,hSector,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hzS:z∈S:=by
    refine ⟨hSector ⟨(1/2,(A+B)/2),⟨by norm_num,by constructor <;> linarith⟩,rfl⟩,?_⟩
    change greenPotential d c (physicalStrip hd c (1/2,(A+B)/2))<1
    rw [physicalStrip_green hd hc (by norm_num:0<(1/2:ℝ))];norm_num
  have hSConn:IsPreconnected S:=actual_truncated_left_sector_preconnected hd hc hAB hB1 one_pos hAL hBL
  have hSsub:S⊆R:=by
    rw [hR]
    exact fun _ hw=>⟨hw.2,connectedComponentIn_subset _ _ hw.1⟩
  change S=connectedComponentIn R z
  apply subset_antisymm
  · exact hSConn.subset_connectedComponentIn hzS hSsub
  · intro w hw
    have hWsub:(connectedComponentIn R z)⊆Gᶜ:=(connectedComponentIn_subset _ _).trans (by rw [hR];exact fun _ hz=>hz.2)
    have hWg:=isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hSsub hzS)) hWsub hw
    have he:connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))=connectedComponentIn Gᶜ z:=connectedComponentIn_eq hzS.1
    refine ⟨he.symm ▸ hWg,?_⟩
    have h:=connectedComponentIn_subset _ _ hw
    rw [hR] at h
    exact h.1

theorem actual_narrow_puzzle_eq_raw_component {d n:ℕ}(hd:2≤d){c q:ℂ}
    (hc:c∈multibrotSet d){A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c q)(hB:B∈landingAngles d hd c q)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A):
    narrowPuzzle hd c n A B=
      connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B 1 q))
        (narrowSample hd c n A B):=by
  let F:=(criticalIter d c)^[n]
  let D:ℝ:=(d:ℝ)^n
  let x:=narrowSample hd c n A B
  let V:=sectorBelow hd c A B 1 q
  let R:=puzzleRegion hd c {phaseAngle A,phaseAngle B} 1
  have hD:0<D:=by dsimp [D];positivity
  have hNorm:∀u∈({phaseAngle A,phaseAngle B}:Set ℂ),‖u‖=1:=by
    intro u hu;rcases mem_insert_iff.1 hu with rfl|hu
    · exact norm_phaseAngle A
    · rw [mem_singleton_iff.1 hu];exact norm_phaseAngle B
  have hFx:F x=physicalStrip hd c (1/2,(A+B)/2):=by
    have hDA:phaseAngle (D*A)=phaseAngle A:=by
      rw [show D=(d^n:ℕ) by simp [D],phaseAngle_pow];exact hAP
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hDA
    have ht:0<1/(2*D):=by positivity
    change F (physicalStrip hd c (1/(2*D),A+(B-A)/(2*D)))=_
    rw [show F=(criticalIter d c)^[n] from rfl,physicalStrip_iterate hd hc ht n]
    change physicalStrip hd c (D*(1/(2*D)),D*(A+(B-A)/(2*D)))=_
    have ht':D*(1/(2*D))=1/2:=by field_simp
    have ha':D*(A+(B-A)/(2*D))=(A+B)/2+(j:ℝ):=by
      calc
        D*(A+(B-A)/(2*D))=D*A+(B-A)/2:=by rw [mul_add];congr 1;field_simp
        _=(A+B)/2+(j:ℝ):=by rw [hj];ring
    rw [ht',ha',physical_turn hd c (1/2) ((A+B)/2) j]
  have hV:V=connectedComponentIn R (F x):=by rw [hFx];exact target_sector_is_full_pair_component hd hc hAB hB1 hA hB
  have hFpre:F⁻¹' R=puzzleRegion hd c (narrowPhases d n A B) (1/D):=
    actual_puzzle_region_preimage_exact hd hc hNorm 1 n
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q):=by simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨_,_,_,_,hLeft,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hxV:F x∈V:=by
    rw [hFx]
    refine ⟨hLeft ⟨(1/2,(A+B)/2),⟨by norm_num,by constructor <;> linarith⟩,rfl⟩,?_⟩
    change greenPotential d c (physicalStrip hd c (1/2,(A+B)/2))<1
    rw [physicalStrip_green hd hc (by norm_num:0<(1/2:ℝ))];norm_num
  have hxR:F x∈R:=by rw [hV] at hxV;exact connectedComponentIn_subset _ _ hxV
  change connectedComponentIn (puzzleRegion hd c (narrowPhases d n A B) (1/D)) x=connectedComponentIn (F⁻¹' V) x
  rw [←hFpre]
  apply subset_antisymm
  · have hSub:F '' connectedComponentIn (F⁻¹' R) x⊆V:=by
      rw [hV]
      have hC:IsPreconnected (F '' connectedComponentIn (F⁻¹' R) x):=
        isPreconnected_connectedComponentIn.image _ (return_continuous d c n).continuousOn
      exact hC.subset_connectedComponentIn (mem_image_of_mem F (mem_connectedComponentIn hxR))
        (fun _ hz=>by obtain ⟨z,hz,rfl⟩:=hz;exact (connectedComponentIn_subset _ _ hz: z∈F⁻¹' R))
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hxR)
      (fun z hz=>hSub (mem_image_of_mem F hz))
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hxV)
      (fun z hz=>by have hz':z∈F⁻¹' V:=connectedComponentIn_subset _ _ hz;
                     rw [hV] at hz';exact (connectedComponentIn_subset _ _ hz':F z∈R))

end GeneralMultibrot.ActualNarrowPuzzleRegion
