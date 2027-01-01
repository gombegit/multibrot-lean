/-
Exact corrected first satellite-renormalization criterion for the
actual common complete dividing puzzle. It is depth ONE critical
piece recurrence, equivalently true critical-value characteristic-gap
recurrence, not the insufficient depth-zero critical-sector condition.
-/
module
public import GeneralMultibrot.ActualCommonYoccozItinerary
public import GeneralMultibrot.ActualFixedSatelliteOrbitCriterion
public import GeneralMultibrot.ActualAdjacentStarCellRefinement
public import GeneralMultibrot.ActualCharacteristicSector

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualCommonYoccozItinerary
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualCommonInitialPortrait
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualCharacteristicSector
open GeneralMultibrot.ActualFixedSatelliteOrbitCriterion GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualCriticalPairPuzzleItinerary
namespace GeneralMultibrot.ActualCommonSatelliteInitialChoice
set_option maxHeartbeats 2800000

/-- Complete true cut of the actual landed-phase family is exactly the
actual full star at its marked point. -/
theorem complete_landed_family_eq_star {d:ℕ} (hd:2≤d) (c x:ℂ):
    completeRaySet hd c (actualLandedPhases d hd c x)=star d hd c x:=by
  ext z
  constructor
  · rintro ⟨u,hu,⟨t,ht,he⟩|hL⟩
    · exact mem_iUnion₂.2 ⟨u,hu,Or.inr ⟨t,ht,he⟩⟩
    · exact mem_iUnion₂.2 ⟨u,hu,Or.inl (tendsto_nhds_unique hL hu.2)⟩
  · intro hz
    obtain ⟨u,hu,hz⟩:=mem_iUnion₂.mp hz
    rcases hz with hz|⟨t,ht,he⟩
    · exact ⟨u,hu,Or.inr (hz.symm ▸ hu.2)⟩
    · exact ⟨u,hu,Or.inl ⟨t,ht,he⟩⟩

/-- The actual initial component containing the critical value equals
the true adjacent characteristic-gap sector below the actual cap. -/
theorem actual_initial_value_piece_eq_characteristic {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} (hH:0<H)
    (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1) (hcS:c∈gapSector hd c b A B):
    connectedComponentIn (puzzleRegion hd c (actualLandedPhases d hd c b) H) c=
      sectorBelow hd c A B H b:=by
  have hK:c∈filledJuliaSet d c:=by
    have he:=criticalOrbit_in_filled_of_connected hd hc 1
    simpa only [criticalOrbit_one_of_pos (by omega:0<d)] using he
  have hcR:c∈sectorBelow hd c A B H b:=⟨hcS,by change greenPotential d c c<H;rw [greenPotential_zero_of_mem_filled hd hK];exact hH⟩
  have hEq:puzzleRegion hd c (actualLandedPhases d hd c b) H=(truncatedCuts d hd c {b} H)ᶜ:=by
    rw [puzzleRegion,complete_landed_family_eq_star,truncatedCuts]
    have he:oldCuts d hd c {b}=star d hd c b:=by simp [oldCuts]
    rw [he]
    ext z;simp [outer,not_le,and_comm]
  rw [hEq]
  exact actual_adjacent_single_star_cell hd hc hH hG hB1 hcR

/-- Relative-component pullback, without assuming any abstract graph
homeomorphism. The component of the full region preimage containing
x is the component of the preimage of the actual target component
containing f(x). -/
theorem component_preimage_of_component {F:ℂ→ℂ} (hF:Continuous F) {T:Set ℂ} {x:ℂ} (hx:F x∈T):
    connectedComponentIn (F ⁻¹' T) x=
      connectedComponentIn (F ⁻¹' connectedComponentIn T (F x)) x:=by
  let U:=connectedComponentIn (F ⁻¹' T) x
  let V:=connectedComponentIn T (F x)
  let W:=connectedComponentIn (F ⁻¹' V) x
  have hxU:x∈U:=mem_connectedComponentIn hx
  have hxV:F x∈V:=mem_connectedComponentIn hx
  have hMap:MapsTo F U V:=by
    have hConn:IsPreconnected (F '' U):=isPreconnected_connectedComponentIn.image _ hF.continuousOn
    have hUS:U⊆F ⁻¹' T:=connectedComponentIn_subset _ _
    have hSub:F '' U⊆T:=by rintro _ ⟨z,hz,rfl⟩;exact hUS hz
    exact fun z hz=>hConn.subset_connectedComponentIn (mem_image_of_mem F hxU) hSub (mem_image_of_mem F hz)
  have hWV:W⊆F ⁻¹' V:=connectedComponentIn_subset _ _
  have hVT:V⊆T:=connectedComponentIn_subset _ _
  change U=W
  exact subset_antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxU (fun z hz=>hMap hz))
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hxV)
      (fun z hz=>hVT (hWV hz)))

/-- Exact corrected depth-one actual critical piece is the preimage
component of the physical characteristic sector, including cap. -/
theorem actual_depth_one_piece_eq_value_preimage {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} (hH:0<H)
    (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1) (hcS:c∈gapSector hd c b A B):
    connectedComponentIn (puzzleRegion hd c (pulledPhases d 1 (actualLandedPhases d hd c b)) (H/(d:ℝ))) 0=
      connectedComponentIn (criticalIter d c ⁻¹' sectorBelow hd c A B H b) 0:=by
  let T:=puzzleRegion hd c (actualLandedPhases d hd c b) H
  have hPre:=actual_puzzle_region_preimage_exact hd hc (A:=actualLandedPhases d hd c b) (fun u hu=>hu.1) H 1
  rw [iterate_one,pow_one] at hPre
  have hV:=actual_initial_value_piece_eq_characteristic hd hc hH hG hB1 hcS
  have hK:c∈filledJuliaSet d c:=by
    have he:=criticalOrbit_in_filled_of_connected hd hc 1
    simpa only [criticalOrbit_one_of_pos (by omega:0<d)] using he
  have hcT:c∈T:=by
    refine ⟨?_,?_⟩
    · change greenPotential d c c<H
      rw [greenPotential_zero_of_mem_filled hd hK];exact hH
    · rw [complete_landed_family_eq_star]
      intro hcut
      exact disjoint_left.1 (complete_star_avoids_adjacent_sector hd hc hG hB1) hcut hcS
  have h0:criticalIter d c 0=c:=PolynomialCovering.criticalIter_zero (by omega:0<d) c
  have hFc:Continuous (criticalIter d c):=by simpa only [iterate_one] using return_continuous d c 1
  have hComp:=component_preimage_of_component hFc (x:=0) (T:=T) (h0.symm ▸ hcT)
  rw [h0] at hComp
  rw [←hPre,hComp,hV]

/-- Every true dividing fixed portrait has a genuine characteristic
adjacent gap, whose full phase period agrees with that of its anchor. -/
theorem actual_fixed_characteristic_from_anchor {d q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b u:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    (hu:u∈actualLandedPhases d hd c b) (huN:u^d≠u) (huP:u^(d^q)=u)
    (huM:∀j:ℕ,0<j→u^(d^j)=u→q≤j):
    ∃A B:ℝ,NextGap (landingAngles d hd c b) A B∧B<A+1∧
      (phaseAngle A)^(d^q)=phaseAngle A∧
      (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→q≤j)∧c∈gapSector hd c b A B:=by
  obtain ⟨θ,hθ⟩:=exists_real_angle hu.1
  obtain ⟨η,hη⟩:=exists_real_angle (show ‖u^d‖=1 by simp [norm_pow,hu.1])
  have hθL:θ∈landingAngles d hd c b:=by change Tendsto (rayPt _ c (phaseAngle θ)) _ _;rw [hθ];exact hu.2
  have hηL:η∈landingAngles d hd c b:=by
    change Tendsto (rayPt _ c (phaseAngle η)) _ _
    have he:=image_ray_lands hd (globalChart d hd) hc.1 hu.1 1 hu.2
    rw [pow_one,hb.periodic.2] at he
    rwa [hη]
  have hNe:phaseAngle θ≠phaseAngle η:=by rw [hθ,hη];exact huN.symm
  have hP:(phaseAngle θ)^(d^q)=phaseAngle θ:=by rwa [hθ]
  have hM:∀j:ℕ,0<j→(phaseAngle θ)^(d^j)=phaseAngle θ→q≤j:=by simpa [hθ] using huM
  obtain ⟨i,hi,A,B,_,_,hAB,hB1,hA,hB,hAP,hBP,hAM,hFix,hRep,hcU,hMin,hEx,hAvoid⟩:=
    actual_repelling_characteristic_sector hd hc.1 hb (hc.2.1 b 1 hb.periodic) (by omega) hθL hηL hNe hP hM
  have hi0:i=0:=by omega
  subst i
  refine ⟨A,B,⟨hA,hB,hAB,hB1.le,?_⟩,hB1,hAP,hAM,hcU⟩
  intro t ht
  exact (hEx 0 t ht).1

/-- True simultaneous immediate-satellite choice, and true first
noncentral escape times, derived from the initial common itinerary.
Both sides use actual depth-one puzzle regions, not solely the
critical depth-zero sector. -/
theorem actual_common_fixed_satellite_value_itinerary {d:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b):
    ∃ x y:ℂ,∃q:ℕ,2≤q∧ExactPeriodicPoint d a x 1∧ExactPeriodicPoint d b y 1∧
      ∃A B C D:ℝ,
      NextGap (landingAngles d hd a x) A B∧B<A+1∧
      NextGap (landingAngles d hd b y) C D∧D<C+1∧
      (phaseAngle A)^(d^q)=phaseAngle A∧(phaseAngle C)^(d^q)=phaseAngle C∧
      (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→q≤j)∧
      (∀j:ℕ,0<j→(phaseAngle C)^(d^j)=phaseAngle C→q≤j)∧
      a∈gapSector hd a x A B∧b∈gapSector hd b y C D∧
      ∀j:ℕ,((criticalIter d a)^[q])^[j] a∈gapSector hd a x A B↔
        ((criticalIter d b)^[q])^[j] b∈gapSector hd b y C D:=by
  obtain ⟨x,y,q,hq,hx,hy,⟨u,hu,huN,huP,huM⟩,hP,hQ,hIt⟩:=actual_common_yoccoz_critical_itinerary hd ha hb hCut
  obtain ⟨A,B,hG,hB1,hAP,hAM,haS⟩:=actual_fixed_characteristic_from_anchor hd hq ha hx hu huN huP huM
  have huB:u∈actualLandedPhases d hd b y:=hP ▸ hu
  obtain ⟨C,D,hG',hD1,hCP,hCM,hbS⟩:=actual_fixed_characteristic_from_anchor hd hq hb hy huB huN huP huM
  refine ⟨x,y,q,hq,hx,hy,A,B,C,D,hG,hB1,hG',hD1,hAP,hCP,hAM,hCM,haS,hbS,?_⟩
  intro j
  have he:=hIt 1 1 one_pos one_pos 1 0 (q*j)
  simp only [pow_one,criticalOrbit_zero] at he
  have hEa:=actual_depth_one_piece_eq_value_preimage hd ha.1 one_pos hG hB1 haS
  have hEb:=actual_depth_one_piece_eq_value_preimage hd hb.1 one_pos hG' hD1 hbS
  rw [hEa,hEb] at he
  change (criticalIter d a)^[q*j] 0∈connectedComponentIn (criticalIter d a ⁻¹' sectorBelow hd a A B 1 x) 0↔
    (criticalIter d b)^[q*j] 0∈connectedComponentIn (criticalIter d b ⁻¹' sectorBelow hd b C D 1 y) 0 at he
  exact (actual_depth_one_critical_membership_iff_value_sector (q:=q) hd ha.1 one_pos hG hB1 haS j).symm.trans
    (he.trans (actual_depth_one_critical_membership_iff_value_sector (q:=q) hd hb.1 one_pos hG' hD1 hbS j))

/-- Genuine simultaneous choice of the corrected immediate-satellite
return or a common earliest noncentral q-return failure. In the
satellite alternative actual degree-d polynomial-like return data
are produced for both polynomials, with the true characteristic-value
little phase attached to the common fixed dividing mark. -/
theorem actual_common_immediate_satellite_returns_or_first_escape {d:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b):
    ∃ x y:ℂ,∃q:ℕ,2≤q∧ExactPeriodicPoint d a x 1∧ExactPeriodicPoint d b y 1∧
      ∃A B C D:ℝ,
      NextGap (landingAngles d hd a x) A B∧B<A+1∧
      NextGap (landingAngles d hd b y) C D∧D<C+1∧
      (∀j:ℕ,((criticalIter d a)^[q])^[j] a∈gapSector hd a x A B↔
        ((criticalIter d b)^[q])^[j] b∈gapSector hd b y C D)∧
      ((∃L:LittleReturn d a q,∃L':LittleReturn d b q,
          L.U=connectedComponentIn (((criticalIter d a)^[q]) ⁻¹' L.V) 0∧
          L'.U=connectedComponentIn (((criticalIter d b)^[q]) ⁻¹' L'.V) 0∧
          IsPreconnected L.V∧Bornology.IsBounded L.V∧IsPreconnected L.Vᶜ∧
          IsPreconnected L'.V∧Bornology.IsBounded L'.V∧IsPreconnected L'.Vᶜ∧
          (∀ z∈L.U,∀ i:ℕ,0 < i → i < q →(criticalIter d a)^[i] z≠0)∧
          (∀ z∈L'.U,∀ i:ℕ,0 < i → i < q →(criticalIter d b)^[i] z≠0)∧
          (0:ℂ)∈littleFill L∧(0:ℂ)∈littleFill L'∧
          x∈criticalIter d a '' littleFill L∧y∈criticalIter d b '' littleFill L'∧
          a∈criticalIter d a '' littleFill L∧b∈criticalIter d b '' littleFill L'∧
          (criticalIter d a '' littleFill L)⊆closure (gapSector hd a x A B)∧
          (criticalIter d b '' littleFill L')⊆closure (gapSector hd b y C D))∨
        (∃l:ℕ,0<l∧(∀ j < l,((criticalIter d a)^[q])^[j] a∈gapSector hd a x A B∧
          ((criticalIter d b)^[q])^[j] b∈gapSector hd b y C D)∧
          ((criticalIter d a)^[q])^[l] a∉gapSector hd a x A B∧
          ((criticalIter d b)^[q])^[l] b∉gapSector hd b y C D)):=by
  classical
  obtain ⟨x,y,q,hq,hx,hy,A,B,C,D,hG,hB1,hG',hD1,hAP,hCP,hAM,hCM,haS,hbS,hIt⟩:=actual_common_fixed_satellite_value_itinerary hd ha hb hCut
  refine ⟨x,y,q,hq,hx,hy,A,B,C,D,hG,hB1,hG',hD1,hIt,?_⟩
  by_cases hA:∀j:ℕ,((criticalIter d a)^[q])^[j] a∈gapSector hd a x A B
  · have hB(j:ℕ):((criticalIter d b)^[q])^[j] b∈gapSector hd b y C D:=(hIt j).1 (hA j)
    obtain ⟨L,hLU,hLVc,hLVb,hLVf,hSkip,h0,hX,hAc,_,_,hSec⟩:=
      actual_fixed_satellite_return_from_value_recurrence hd hq ha.1 hx.periodic.2 (ha.2.1 x 1 hx.periodic)
        one_pos hG hB1 hAP hAM hA
    obtain ⟨L',hLU',hLVc',hLVb',hLVf',hSkip',h0',hY,hBc,_,_,hSec'⟩:=
      actual_fixed_satellite_return_from_value_recurrence hd hq hb.1 hy.periodic.2 (hb.2.1 y 1 hy.periodic)
        one_pos hG' hD1 hCP hCM hB
    exact Or.inl ⟨L,L',hLU,hLU',hLVc,hLVb,hLVf,hLVc',hLVb',hLVf',hSkip,hSkip',h0,h0',hX,hY,hAc,hBc,hSec,hSec'⟩
  · obtain ⟨j,hj⟩:=not_forall.mp hA
    let hEx:∃l:ℕ,((criticalIter d a)^[q])^[l] a∉gapSector hd a x A B:=⟨j,hj⟩
    let l:=Nat.find hEx
    have hl:((criticalIter d a)^[q])^[l] a∉gapSector hd a x A B:=Nat.find_spec hEx
    have hl0:0<l:=by
      by_contra! h
      have he:l=0:=by omega
      rw [he,iterate_zero,id_eq] at hl
      exact hl haS
    refine Or.inr ⟨l,hl0,?_,hl,fun h=>hl ((hIt l).2 h)⟩
    intro j hj
    have hjA:((criticalIter d a)^[q])^[j] a∈gapSector hd a x A B:=by
      by_contra h
      exact (not_le_of_gt hj) (Nat.find_min' hEx h)
    exact ⟨hjA,(hIt j).1 hjA⟩

end GeneralMultibrot.ActualCommonSatelliteInitialChoice
