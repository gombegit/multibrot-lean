/-
A common genuine physical relative ray marking determines the exact
same normalized compact puzzle component relation for all pairs of
critical orbit points. Pair partitions are transported up to swap;
finite graph components are recovered by anchored Janiszewski.
No intrinsic rotation or assumed tuning enters.
-/
module
public import GeneralMultibrot.ActualPairedRelativePuzzleMarking
public import GeneralMultibrot.ActualCompactPairSide

@[expose] public section
noncomputable section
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
namespace GeneralMultibrot.ActualPairedRelativePuzzleComponents
set_option maxHeartbeats 4000000

theorem distinct_phases_ordered_angles {u v:ℂ} (hu:‖u‖=1) (hv:‖v‖=1) (hne:u≠v) :
    ∃A B:ℝ,A<B∧B<A+1∧phaseAngle A=u∧phaseAngle B=v:=by
  obtain ⟨A,hA⟩:=exists_real_angle hu
  obtain ⟨B0,hB0⟩:=exists_real_angle hv
  let k:=⌊B0-A⌋
  let B:=B0-(k:ℝ)
  have hB:phaseAngle B=v:=by
    dsimp [B]
    rw [sub_eq_add_neg,←Int.cast_neg,phaseAngle_add_int,hB0]
  have h1:(k:ℝ)≤B0-A:=Int.floor_le _
  have h2:B0-A<(k:ℝ)+1:=Int.lt_floor_add_one _
  have hAB:A≤B:=by dsimp [B];linarith
  have hB1:B<A+1:=by dsimp [B];linarith
  have hNe:A≠B:=fun he=>hne (hA.symm.trans ((congrArg phaseAngle he).trans hB))
  exact ⟨A,B,lt_of_le_of_ne hAB hNe,hB1,hA,hB⟩

theorem actual_chart_critical_orbit {d n:ℕ} {hd:2≤d} {a:ℂ} (T:TrackedReturn d hd a n) (C:ModelChart T) :
    ∀i:ℕ,C.J (((criticalIter d a)^[n])^[i] 0)=criticalOrbit d C.a i:=by
  intro i
  induction i with
  | zero=>simpa [criticalOrbit] using C.J0
  | succ i ih=>
    have hk:((criticalIter d a)^[n])^[i] 0∈littleFill T.L:=
      (show MapsTo ((criticalIter d a)^[n]) (littleFill T.L) (littleFill T.L) from fun z hz=>littleFill_return_invariant T.L hz).iterate i T.h0
    rw [iterate_succ_apply',C.Conj _ (C.KV hk),ih]
    simp only [criticalOrbit,iterate_succ_apply']

theorem actual_paired_relative_pair_components {d n q m:ℕ} (hd:2≤d) (hq:0<q)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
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
    actual_shared_ray_pair_returnOrbit_side hd (Nat.mul_pos S.base.hn hq) ha hb hCut hAB hB1 hA hB hA' hB' hAphase hBphase n r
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

/-- The complete actual normalized relative puzzle graphs
have the same critical-pair component relation. This conclusion
does not need equality of numerical intrinsic angle labels. -/
theorem actual_paired_relative_graph_components {d n q m:ℕ} (hd:2≤d) (hq:0<q)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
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
    exact (actual_paired_relative_pair_components hd hq ha hb hCut M hPer hNe (hBase i).symm k l).1 (h i hi)
  · intro h i hi
    have hNe:i≠base i:=(Finset.mem_filter.1 hi).2
    exact (actual_paired_relative_pair_components hd hq ha hb hCut M hPer hNe (hBase i).symm k l).2 (h i hi)

end GeneralMultibrot.ActualPairedRelativePuzzleComponents
