/- The actual all-point relative physical puzzle equivalence
does not need the special initial-pulled-grid family.
It holds for ANY finite dictionary of genuine distinct physical
and model rays, with complete nonsingleton stars and true
local hybrid phase limits. This supplies original-plane finite
QC marked-point separation from the actual model cells without
assuming the normalized parameters share a parameter fiber. -/
module
public import GeneralMultibrot.ActualAllPointRelativePuzzleTransfer
@[expose] public section
noncomputable section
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
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

structure TrueFiniteRelativeMarks {d n:ℕ}{hd:2≤d}{a:ℂ}
    (T:TrackedReturn d hd a n)(Ca:ModelChart T)(ι:Type) where
  phase:ι→ℂ
  za:ι→ℂ
  qa:ι→ℂ
  unit:∀i,‖phase i‖=1
  qaUnit:∀i,‖qa i‖=1
  phaseInj:Injective phase
  qaInj:Injective qa
  zaK:∀i,za i∈littleFill T.L
  zaLand:∀i,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phase i)) (𝓝[>]0) (𝓝 (za i))
  qaLand:∀i,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) Ca.a (qa i)) (𝓝[>]0) (𝓝 (Ca.J (za i)))
  qaLim:∀i,Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (rayPt (fun p=>globalChi d hd p.1 p.2) a (phase i) t)))
    (𝓝[>]0) (𝓝 (qa i))
  two:∀i,∃j,j≠i∧za j=za i

theorem actual_true_finite_relative_pair_component {d n:ℕ}(hd:2≤d)(hn:0<n){a:ℂ}
    (ha:a∈RepellingInfinite d)(T:TrackedReturn d hd a n)(Ca:ModelChart T){ι:Type}
    (M:TrueFiniteRelativeMarks T Ca ι){i j:ι}(hij:i≠j)(hStar:M.za i=M.za j)
    {u v:ℂ}(hu:u∈littleFill T.L)(hv:v∈littleFill T.L)
    (huN:u≠M.za i)(hvN:v≠M.za i):
    v∈connectedComponentIn (pairCompact hd a (M.phase i) (M.phase j) (M.za i))ᶜ u↔
      Ca.J v∈connectedComponentIn (pairCompact hd Ca.a (M.qa i) (M.qa j) (Ca.J (M.za i)))ᶜ (Ca.J u):=by
  obtain ⟨A,B,hAB,hB1,hAi,hBj⟩:=distinct_phases_ordered_angles (M.unit i) (M.unit j)
    (fun he=>hij (M.phaseInj he))
  obtain ⟨P,Q,hPQ,hQ1,hPi,hQj⟩:=distinct_phases_ordered_angles (M.qaUnit i) (M.qaUnit j)
    (fun he=>hij (M.qaInj he))
  have hA:A∈landingAngles d hd a (M.za i):=by
    change Tendsto (rayPt _ a (phaseAngle A)) _ _
    rw [hAi];exact M.zaLand i
  have hB:B∈landingAngles d hd a (M.za i):=by
    change Tendsto (rayPt _ a (phaseAngle B)) _ _
    rw [hBj,hStar];exact M.zaLand j
  have hP:P∈landingAngles d hd Ca.a (Ca.J (M.za i)):=by
    change Tendsto (rayPt _ Ca.a (phaseAngle P)) _ _
    rw [hPi];exact M.qaLand i
  have hQ:Q∈landingAngles d hd Ca.a (Ca.J (M.za i)):=by
    change Tendsto (rayPt _ Ca.a (phaseAngle Q)) _ _
    rw [hQj,hStar];exact M.qaLand j
  have hAP:Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (physicalStrip hd a (t,A)))) (𝓝[>]0) (𝓝 (phaseAngle P)):=by
    simp only [physicalStrip_eq_angle_ray,hAi,hPi];exact M.qaLim i
  have hBQ:Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (physicalStrip hd a (t,B)))) (𝓝[>]0) (𝓝 (phaseAngle Q)):=by
    simp only [physicalStrip_eq_angle_ray,hBj,hQj];exact M.qaLim j
  have hSub:littleFill T.L⊆T.L.V:=(littleFill_subset_U _).trans (subset_closure.trans T.L.closureIn)
  have hK:littleFill T.L⊆filledJuliaSet d a:=fun z hz=>littleCycle_subset_filled hn _
    (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  have huM:Ca.J u∈filledJuliaSet d Ca.a:=Ca.Img ▸ mem_image_of_mem Ca.J hu
  have hvM:Ca.J v∈filledJuliaSet d Ca.a:=Ca.Img ▸ mem_image_of_mem Ca.J hv
  have huMN:Ca.J u≠Ca.J (M.za i):=fun h=>huN (Ca.Ji (hSub hu) (hSub (M.zaK i)) h)
  have hvMN:Ca.J v≠Ca.J (M.za i):=fun h=>hvN (Ca.Ji (hSub hv) (hSub (M.zaK i)) h)
  have hPhysical:=actual_compact_pair_same_side_iff hd ha.1 hAB hB1 hA hB (hK hu) (hK hv) huN hvN
  have hModel:=actual_compact_pair_same_side_iff hd Ca.ha.1 hPQ hQ1 hP hQ huM hvM huMN hvMN
  have hIntrinsic:=actual_intrinsic_same_side_iff hd hn ha T Ca (M.zaK i) hu hv
    huN hvN hAB hB1 hPQ hQ1 hA hB hP hQ hAP hBQ
  rw [hAi,hBj] at hPhysical
  rw [hPi,hQj] at hModel
  exact hPhysical.trans (hIntrinsic.trans hModel.symm)

theorem actual_true_finite_relative_graph_component {d n:ℕ}(hd:2≤d)(hn:0<n){a:ℂ}
    (ha:a∈RepellingInfinite d)(T:TrackedReturn d hd a n)(Ca:ModelChart T)
    {ι:Type}[Finite ι](M:TrueFiniteRelativeMarks T Ca ι)(hX:Nonempty ι)
    {u v:ℂ}(hu:u∈littleFill T.L)(hv:v∈littleFill T.L)
    (huN:∀i,u≠M.za i)(hvN:∀i,v≠M.za i):
    v∈connectedComponentIn (finiteCompactGraph hd a M.phase M.za)ᶜ u↔
      Ca.J v∈connectedComponentIn (finiteCompactGraph hd Ca.a M.qa (Ca.J∘M.za))ᶜ (Ca.J u):=by
  classical
  letI:Fintype ι:=Fintype.ofFinite ι
  let chooseAt(p:ℂ):ι:=if h:∃i:ι,M.za i=p then Classical.choose h else Classical.choice hX
  let base(i:ι):ι:=chooseAt (M.za i)
  have hBase(i:ι):M.za (base i)=M.za i:=by
    have h:∃j:ι,M.za j=M.za i:=⟨i,rfl⟩
    simp only [base,chooseAt,dif_pos h]
    exact Classical.choose_spec h
  have hEq(i j:ι)(h:M.za i=M.za j):base i=base j:=congrArg chooseAt h
  let s:Finset ι:=Finset.univ.filter (fun i=>i≠base i)
  have hCover(i:ι):i∈s∨∃j∈s,base j=i:=by
    by_cases he:i=base i
    · obtain ⟨j,hji,hj⟩:=M.two i
      have hB:base j=i:=(hEq j i hj).trans he.symm
      have hjs:j∈s:=by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,hB];exact hji
      exact Or.inr ⟨j,hjs,hB⟩
    · exact Or.inl (by simp [s,he])
  have hs:s.Nonempty:=by
    let u:ι:=Classical.choice hX
    rcases hCover u with h|⟨j,hj,_⟩
    · exact ⟨_,h⟩
    · exact ⟨j,hj⟩
  have hSub:littleFill T.L⊆T.L.V:=(littleFill_subset_U _).trans (subset_closure.trans T.L.closureIn)
  have hGP:=actual_compact_graph_same_component_iff hd ha.1 M.phase M.za M.unit M.phaseInj M.zaLand
    base hBase hEq s hs hCover (a:=u) (b:=v)
  have hGM:=actual_compact_graph_same_component_iff hd Ca.ha.1 M.qa (Ca.J∘M.za) M.qaUnit M.qaInj M.qaLand
    base (fun i=>congrArg Ca.J (hBase i))
    (fun i j h=>hEq i j (Ca.Ji (hSub (M.zaK i)) (hSub (M.zaK j)) h)) s hs hCover
    (a:=Ca.J u) (b:=Ca.J v)
  rw [hGP,hGM]
  constructor
  · intro h i hi
    have hNe:i≠base i:=(Finset.mem_filter.1 hi).2
    exact (actual_true_finite_relative_pair_component hd hn ha T Ca M hNe (hBase i).symm hu hv (huN i) (hvN i)).1 (h i hi)
  · intro h i hi
    have hNe:i≠base i:=(Finset.mem_filter.1 hi).2
    exact (actual_true_finite_relative_pair_component hd hn ha T Ca M hNe (hBase i).symm hu hv (huN i) (hvN i)).2 (h i hi)


theorem actual_true_finite_relative_slit_component {d n:ℕ}(hd:2≤d)(hn:0<n){a:ℂ}
    (ha:a∈RepellingInfinite d)(T:TrackedReturn d hd a n)(Ca:ModelChart T)
    {ι:Type}[Finite ι](M:TrueFiniteRelativeMarks T Ca ι)(hX:Nonempty ι)
    {H H':ℝ}(hH:0<H)(hH':0<H')
    {u v:ℂ}(hu:u∈littleFill T.L)(hv:v∈littleFill T.L)
    (huN:∀i,u≠M.za i)(hvN:∀i,v≠M.za i):
    v∈connectedComponentIn (puzzleRegion hd a (range M.phase) H) u↔
      Ca.J v∈connectedComponentIn (puzzleRegion hd Ca.a (range M.qa) H') (Ca.J u):=by
  have hK:littleFill T.L⊆filledJuliaSet d a:=fun z hz=>littleCycle_subset_filled hn _
    (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  have hSub:littleFill T.L⊆T.L.V:=(littleFill_subset_U _).trans (subset_closure.trans T.L.closureIn)
  have huM:Ca.J u∈filledJuliaSet d Ca.a:=Ca.Img ▸ mem_image_of_mem Ca.J hu
  have hvM:Ca.J v∈filledJuliaSet d Ca.a:=Ca.Img ▸ mem_image_of_mem Ca.J hv
  have huMN(i:ι):Ca.J u≠Ca.J (M.za i):=fun h=>huN i (Ca.Ji (hSub hu) (hSub (M.zaK i)) h)
  have hDiff:=actual_true_finite_relative_graph_component hd hn ha T Ca M hX hu hv huN hvN
  have hP:=actual_compact_graph_component_eq_slit hd ha.1 M.phase M.za M.unit M.zaLand (hK hu) huN
  have hM:=actual_compact_graph_component_eq_slit hd Ca.ha.1 M.qa (Ca.J∘M.za) M.qaUnit M.qaLand huM huMN
  rw[hP,hM] at hDiff
  letI:Fintype ι:=Fintype.ofFinite ι
  have hAF:∀z∈range M.phase,‖z‖=1:=by rintro _ ⟨i,rfl⟩;exact M.unit i
  have hAL:∀z∈range M.phase,∃v:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a z) (𝓝[>]0) (𝓝 v):=by
    rintro _ ⟨i,rfl⟩;exact ⟨M.za i,M.zaLand i⟩
  have hMF:∀z∈range M.qa,‖z‖=1:=by rintro _ ⟨i,rfl⟩;exact M.qaUnit i
  have hML:∀z∈range M.qa,∃v:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) Ca.a z) (𝓝[>]0) (𝓝 v):=by
    rintro _ ⟨i,rfl⟩;exact ⟨Ca.J (M.za i),M.qaLand i⟩
  have hAheight:=actual_puzzle_phase_family_any_height hd ha.1 (finite_range M.phase) hAF hAL
    (hK hu) (hK hv) hH one_pos
  have hMheight:=actual_puzzle_phase_family_any_height hd Ca.ha.1 (finite_range M.qa) hMF hML huM hvM one_pos hH'
  exact hAheight.trans (hDiff.trans hMheight)

end GeneralMultibrot.ActualNormalizedFilledEnd
