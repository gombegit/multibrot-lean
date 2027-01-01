/- Actual parameter-side finite prefix prerequisite: complete lifted
relative puzzle cuts separate physical critical orbit multiples exactly
as the terminal model cuts do. No numerical normalization of model
angles and no tuning homeomorphism are required. -/
module
public import GeneralMultibrot.ActualSharedRelativeChartSelection
public import GeneralMultibrot.ActualRelativeSlitGraph
public import GeneralMultibrot.ActualRelativeFirstKingdom
public import GeneralMultibrot.ActualNoncentralFirstKingdom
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
namespace GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer
set_option maxHeartbeats 3000000

/-- On a single genuine hybrid chart, both co-landing pair cuts
have the same physical critical-orbit side relation. -/
theorem actual_left_pair_physical_component {d n m:ℕ}(hd:2≤d)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}{Ca:ModelChart S.base.left}{Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m){i j:M.X}(hij:i≠j)(hStar:M.za i=M.za j)(k l:ℕ):
    criticalOrbit d a (n*l)∈connectedComponentIn (pairCompact hd a (i:ℂ) (j:ℂ) (M.za i))ᶜ (criticalOrbit d a (n*k))↔
      criticalOrbit d Ca.a l∈connectedComponentIn (pairCompact hd Ca.a (M.qa i) (M.qa j) (Ca.J (M.za i)))ᶜ (criticalOrbit d Ca.a k):=by
  obtain ⟨A,B,hAB,hB1,hAi,hBj⟩:=distinct_phases_ordered_angles (M.unit i) (M.unit j)
    (fun he=>hij (Subtype.ext he))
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
  have hOld(r:ℕ):((criticalIter d a)^[n])^[r] 0=criticalOrbit d a (n*r):=by rw [criticalOrbit,iterate_mul]
  have hK(r:ℕ):criticalOrbit d a (n*r)∈littleFill S.base.left.L:=by
    rw [←hOld]
    exact (show MapsTo ((criticalIter d a)^[n]) (littleFill S.base.left.L) (littleFill S.base.left.L)
      from fun z hz=>littleFill_return_invariant S.base.left.L hz).iterate r S.base.left.h0
  have hJ(r:ℕ):Ca.J (criticalOrbit d a (n*r))=criticalOrbit d Ca.a r:=by rw [←hOld];exact actual_chart_critical_orbit S.base.left Ca r
  have hNe(r:ℕ):criticalOrbit d a (n*r)≠M.za i:=M.awayA i (n*r)
  have hJNe(r:ℕ):criticalOrbit d Ca.a r≠Ca.J (M.za i):=by
    rw [←hJ]
    intro he
    have hSub:littleFill S.base.left.L⊆S.base.left.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
    exact hNe r (Ca.Ji (hSub (hK r)) (hSub (M.zaK i)) he)
  have hPhysical:=actual_compact_pair_same_side_iff hd ha.1 hAB hB1 hA hB
    (criticalOrbit_in_filled_of_connected hd ha.1 (n*k)) (criticalOrbit_in_filled_of_connected hd ha.1 (n*l)) (hNe k) (hNe l)
  have hModel:=actual_compact_pair_same_side_iff hd Ca.ha.1 hPQ hQ1 hP hQ
    (criticalOrbit_in_filled_of_connected hd Ca.ha.1 k) (criticalOrbit_in_filled_of_connected hd Ca.ha.1 l) (hJNe k) (hJNe l)
  have hIntrinsic:=actual_intrinsic_same_side_iff hd S.base.hn ha S.base.left Ca (M.zaK i) (hK k) (hK l)
    (hNe k) (hNe l) hAB hB1 hPQ hQ1 hA hB hP hQ hAP hBQ
  rw [hAi,hBj] at hPhysical
  rw [hPi,hQj] at hModel
  rw [hJ k,hJ l] at hIntrinsic
  exact hPhysical.trans (hIntrinsic.trans hModel.symm)

/-- Exact complete finite graph correspondence on physical multiples
of the old period and model critical iterates. -/
theorem actual_left_graph_physical_component {d n m:ℕ}(hd:2≤d)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}{Ca:ModelChart S.base.left}{Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m)(hX:M.X.Nonempty)(k l:ℕ):
    criticalOrbit d a (n*l)∈connectedComponentIn (finiteCompactGraph hd a (fun i:M.X=>(i:ℂ)) M.za)ᶜ (criticalOrbit d a (n*k))↔
      criticalOrbit d Ca.a l∈connectedComponentIn (finiteCompactGraph hd Ca.a M.qa (Ca.J∘M.za))ᶜ (criticalOrbit d Ca.a k):=by
  classical
  letI:Fintype M.X:=M.Fin.fintype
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
  have hSub:littleFill S.base.left.L⊆S.base.left.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
  have hGP:=actual_compact_graph_same_component_iff hd ha.1 (fun i:M.X=>(i:ℂ)) M.za M.unit Subtype.val_injective M.zaLand
    base hBase hEq s hs hCover (a:=criticalOrbit d a (n*k)) (b:=criticalOrbit d a (n*l))
  have hGM:=actual_compact_graph_same_component_iff hd Ca.ha.1 M.qa (Ca.J∘M.za) M.qaUnit M.qaInj M.qaLand
    base (fun i=>congrArg Ca.J (hBase i))
    (fun i j h=>hEq i j (Ca.Ji (hSub (M.zaK i)) (hSub (M.zaK j)) h)) s hs hCover
    (a:=criticalOrbit d Ca.a k) (b:=criticalOrbit d Ca.a l)
  rw [hGP,hGM]
  constructor
  · intro h i hi
    have hNe:i≠base i:=(Finset.mem_filter.1 hi).2
    exact (actual_left_pair_physical_component hd ha M hNe (hBase i).symm k l).1 (h i hi)
  · intro h i hi
    have hNe:i≠base i:=(Finset.mem_filter.1 hi).2
    exact (actual_left_pair_physical_component hd ha M hNe (hBase i).symm k l).2 (h i hi)

/-- The whole slit puzzle relation, at positive height one, lifts from
the terminal model to the genuine physical plane, not its abstract
copy. -/
theorem actual_left_slit_physical_component {d n m:ℕ}(hd:2≤d)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}{Ca:ModelChart S.base.left}{Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m)(hX:M.X.Nonempty)(k l:ℕ):
    criticalOrbit d a (n*l)∈connectedComponentIn (puzzleRegion hd a M.X 1) (criticalOrbit d a (n*k))↔
      criticalOrbit d Ca.a l∈connectedComponentIn (puzzleRegion hd Ca.a (pulledPhases d m (actualLandedPhases d hd Ca.a (Ca.J x))) 1) (criticalOrbit d Ca.a k):=by
  have hP:=actual_compact_graph_component_eq_slit hd ha.1 (fun i:M.X=>(i:ℂ)) M.za M.unit M.zaLand
    (criticalOrbit_in_filled_of_connected hd ha.1 (n*k)) (fun i=>M.awayA i (n*k))
  have hRange:range (fun i:M.X=>(i:ℂ))=M.X:=by ext v;simp
  rw [hRange] at hP
  have hSub:littleFill S.base.left.L⊆S.base.left.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
  have hNe(i:M.X):criticalOrbit d Ca.a k≠Ca.J (M.za i):=by
    rw [←actual_chart_critical_orbit S.base.left Ca k]
    intro he
    have hz:((criticalIter d a)^[n])^[k] 0∈littleFill S.base.left.L:=
      (show MapsTo ((criticalIter d a)^[n]) (littleFill S.base.left.L) (littleFill S.base.left.L)
        from fun z hz=>littleFill_return_invariant S.base.left.L hz).iterate k S.base.left.h0
    have he':((criticalIter d a)^[n])^[k] 0=M.za i:=Ca.Ji (hSub hz) (hSub (M.zaK i)) he
    exact M.awayA i (n*k) (by rw [criticalOrbit,iterate_mul];exact he')
  have hM:=actual_compact_graph_component_eq_slit hd Ca.ha.1 M.qa (Ca.J∘M.za) M.qaUnit M.qaLand
    (criticalOrbit_in_filled_of_connected hd Ca.ha.1 k) hNe
  rw [M.qaRange] at hM
  rw [←hP,←hM]
  exact actual_left_graph_physical_component hd ha M hX k l

/-- Actual marking selected from the original finite-cut-equivalent
physical pair, preserving the terminal model's critical itinerary
relative to a literal finite global physical phase set. -/
theorem actual_shared_relative_physical_itinerary {d n:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(m:ℕ){R:ℝ}(hR:0<R):
    ∃X:Set ℂ,X.Finite∧X=physicalFullPulledPhases S.base.left m C.x∧
      ∀k l:ℕ,criticalOrbit d a (n*l)∈connectedComponentIn (puzzleRegion hd a X 1) (criticalOrbit d a (n*k))↔
        criticalOrbit d C.Ca.a l∈connectedComponentIn (puzzleRegion hd C.Ca.a
          (pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))) R) (criticalOrbit d C.Ca.a k):=by
  obtain ⟨M,hM⟩:=actual_shared_relative_puzzle_marking hd ha hb hCut C m
  exact ⟨M.X,M.Fin,M.Xleft,fun k l=>(actual_left_slit_physical_component hd ha M hM k l).trans
    (actual_normalized_critical_puzzle_height hd C.Ca.ha C.hxMod m k l one_pos hR)⟩

/-- Genuine physical exclusion of every positive absolute multiple
of old period n whenever the selected terminal relative central
piece is nonreturning. The finite physical phase cut set consists
only of actual rays landing on marked old preimage vertices. -/
theorem actual_terminal_relative_nonreturn_excludes_multiples {d n:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(m:ℕ){R:ℝ}(hR:0<R)
    (hNo:∀ j : ℕ, 0 < j → criticalOrbit d C.Ca.a j ∉ centralPiece hd C.Ca.a (C.Ca.J C.x) R m):
    ∃X:Set ℂ,X.Finite∧X⊆pulledPhases d (n*m) (actualLandedPhases d hd a C.x)∧
      ∀j:ℕ,0 < j → criticalOrbit d a (n*j)∉connectedComponentIn (puzzleRegion hd a X 1) 0:=by
  obtain ⟨X,hX,hEq,hIt⟩:=actual_shared_relative_physical_itinerary hd ha hb hCut C m (show 0<R/(d:ℝ)^m by positivity)
  refine ⟨X,hX,?_,?_⟩
  · intro u hu
    rw [hEq] at hu
    obtain ⟨v,hv,hunit,hpow,_⟩:=mem_iUnion₂.1 hu
    exact ⟨hunit,hpow.symm ▸ hv⟩
  · intro j hj h
    have hm:= (hIt 0 j).1 (by simpa only [Nat.mul_zero,criticalOrbit_zero] using h)
    exact hNo j hj (by simpa only [centralPiece,criticalOrbit_zero] using hm)

end GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer
