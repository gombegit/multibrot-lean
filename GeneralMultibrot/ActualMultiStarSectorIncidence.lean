/- Local uniqueness of a finite physical puzzle piece at a marked
dividing vertex in one actual adjacent sector. The exact periodic
return fixes its ray sectors. All graph cuts are genuine. -/
module
public import GeneralMultibrot.ActualMultiStarGeometry
public import GeneralMultibrot.ActualFixedSectorComplements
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
open GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualMultiStarSectorIncidence
set_option maxHeartbeats 2500000

theorem complete_star_eq {d:ℕ}(hd:2≤d)(c b:ℂ):
    star d hd c b=completeRaySet hd c (actualLandedPhases d hd c b):=by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,he⟩:=mem_iUnion₂.1 hz
    refine ⟨u,hu,?_⟩
    rcases he with e|⟨t,ht,he⟩
    · exact Or.inr (e.symm ▸ hu.2)
    · exact Or.inl ⟨t,ht,he⟩
  · rintro ⟨u,hu,⟨t,ht,he⟩|hL⟩
    · exact mem_iUnion₂.2 ⟨u,hu,Or.inr ⟨t,ht,he⟩⟩
    · exact mem_iUnion₂.2 ⟨u,hu,Or.inl (tendsto_nhds_unique hL hu.2)⟩

theorem completeRaySet_mono_local {d:ℕ}(hd:2≤d)(c:ℂ){A B:Set ℂ}(h:A⊆B):
    completeRaySet hd c A⊆completeRaySet hd c B:=by
  rintro z ⟨u,hu,hL⟩
  exact ⟨u,h hu,hL⟩

theorem periodic_star_cut_subset {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b u:ℂ}(hc:c∈RepellingInfinite d)
    (hu:u∈dividingPhases d hd c Q)(hb:u∈actualLandedPhases d hd c b)(n:ℕ):
    star d hd c b⊆completeRaySet hd c (pulledPhases d n (dividingPhases d hd c Q)):=by
  rw [complete_star_eq]
  apply completeRaySet_mono_local
  intro v hv
  have hV: v∈dividingPhases d hd c Q:=(dividing_is_full hd hQ hc hu hb).1 hv
  exact pulledPhases_mono_depth d (dividing_forward hd hQ hc) (Nat.zero_le n)
    ⟨hv.1,by simpa using hV⟩

theorem multiPiece_adjacent_unique {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b u:ℂ}(hc:c∈RepellingInfinite d)
    (hu:u∈dividingPhases d hd c Q)(hb:u∈actualLandedPhases d hd c b)
    {R:ℝ}(hR:0<R)(n:ℕ){x y:ℂ}{A B:ℝ}
    (hG:NextGap (landingAngles d hd c b) A B)(hB1:B<A+1)
    (hx:b∈closure (multiPiece hd c Q R n x))
    (hy:b∈closure (multiPiece hd c Q R n y))
    (hxS:multiPiece hd c Q R n x⊆gapSector hd c b A B)
    (hyS:multiPiece hd c Q R n y⊆gapSector hd c b A B):
    multiPiece hd c Q R n x=multiPiece hd c Q R n y:=by
  let P:=multiPiece hd c Q R n x
  let W:=multiPiece hd c Q R n y
  let U:=gapSector hd c b A B
  have hB:=dividing_periodic_mark hd hQ hc.1 hu.1 hb
  have hStar:=multiStar_props hd hQ hc hB hR n
  obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.1 hStar.2.1 b hStar.1
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  obtain ⟨δ,hδ,L,hL,hLc,hLocal⟩:=actual_sector_local_approach hd hc.1 hG.2.2.1 hB1 hAL hBL hr
  have hNo:=complete_star_avoids_adjacent_sector hd hc.1 hG hB1
  have hLR:L⊆multiRegion hd c Q R n:=by
    intro z hz
    have hzU: z∈U:=(hL hz).1
    have hzV:=connectedComponentIn_subset _ _ (hBall (hL hz).2)
    refine ⟨hzV.1,?_⟩
    rintro ⟨v,hv,hLand⟩
    by_cases he:v∈actualLandedPhases d hd c b
    · exact disjoint_left.1 hNo (complete_star_eq hd c b ▸ (⟨v,he,hLand⟩:z∈completeRaySet hd c (actualLandedPhases d hd c b))) hzU
    · exact hzV.2 ⟨v,⟨hv,he⟩,hLand⟩
  obtain ⟨z,hzBall,hzP⟩:=mem_closure_iff.1 hx _ isOpen_ball (mem_ball_self hδ)
  obtain ⟨w,hwBall,hwW⟩:=mem_closure_iff.1 hy _ isOpen_ball (mem_ball_self hδ)
  have hzL:z∈L:=hLocal ⟨hxS hzP,hzBall⟩
  have hwL:w∈L:=hLocal ⟨hyS hwW,hwBall⟩
  have hwP:w∈P:=by
    change w∈connectedComponentIn (multiRegion hd c Q R n) x
    rw [connectedComponentIn_eq hzP]
    exact hLc.subset_connectedComponentIn hzL hLR hwL
  exact (connectedComponentIn_eq hwP).trans (connectedComponentIn_eq hwW).symm

theorem actual_periodic_adjacent_sector_return {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b u:ℂ}(hc:c∈RepellingInfinite d)
    (hu:u∈dividingPhases d hd c Q)(hb:u∈actualLandedPhases d hd c b)
    {A B:ℝ}(hG:NextGap (landingAngles d hd c b) A B)(hB1:B<A+1):
    ∃r>0,MapsTo ((criticalIter d c)^[Q]) (gapSector hd c b A B∩ball b r) (gapSector hd c b A B):=by
  let D:ℝ:=(d:ℝ)^Q
  have hB:=dividing_periodic_mark hd hQ hc.1 hu.1 hb
  have hFull:actualLandedPhases d hd c b⊆dividingPhases d hd c Q:=(dividing_is_full hd hQ hc hu hb).1
  have hAP:phaseAngle (D*A)=phaseAngle A:=by
    rw [show D=((d^Q:ℕ):ℝ) by simp [D],phaseAngle_pow]
    simpa using (hFull ⟨norm_phaseAngle A,hG.1⟩).1.2
  have hBP:phaseAngle (D*B)=phaseAngle B:=by
    rw [show D=((d^Q:ℕ):ℝ) by simp [D],phaseAngle_pow]
    simpa using (hFull ⟨norm_phaseAngle B,hG.2.1⟩).1.2
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.mp hAP
  have hDA:D*A=A+(j:ℝ):=by linarith
  have hDB:phaseAngle (D*B)=phaseAngle (B+(j:ℝ)):=by rw [phaseAngle_add_int,hBP]
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  have hA'L:Tendsto (fun t=>physicalStrip hd c (t,D*A)) (𝓝[>]0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray,hAP];exact hG.1
  have hB'L:Tendsto (fun t=>physicalStrip hd c (t,B+(j:ℝ))) (𝓝[>]0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray,phaseAngle_add_int];exact hG.2.1
  have hμ:deriv ((criticalIter d c)^[Q]) b≠0:=by
    rw [deriv_iterate_eq_cycleMultiplier]
    exact norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 b Q hB)).ne')
  obtain ⟨r,hr,hMap⟩:=local_periodic_sector_forward hd hc.1 hG.2.2.1 hB1
    (show D*A<B+(j:ℝ) from by linarith [hG.2.2.1]) (show B+(j:ℝ)<D*A+1 from by linarith)
    hDB hAL hBL hA'L hB'L hB.2 hμ
  refine ⟨r,hr,?_⟩
  change MapsTo ((criticalIter d c)^[Q]) (gapSector hd c b A B∩ball b r)
    (gapSector hd c b (D*A) (B+(j:ℝ))) at hMap
  rwa [hDA,gapSector_int_shift] at hMap

end GeneralMultibrot.ActualMultiStarSectorIncidence
