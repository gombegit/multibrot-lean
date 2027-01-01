/-
A common genuine physical relative ray marking determines the exact
same normalized compact puzzle component relation for all pairs of
critical orbit points. Pair partitions are transported up to swap;
finite graph components are recovered by anchored Janiszewski.
No intrinsic rotation or assumed tuning enters.
-/
module
public import GeneralMultibrot.ActualRelativeFirstKingdom
public import GeneralMultibrot.ActualEventualPreimageCutSide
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
open GeneralMultibrot.ActualPairedRelativePuzzleComponents GeneralMultibrot.ActualEventualPreimageCutSide
open GeneralMultibrot.ActualRelativeSlitGraph GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualFiniteCutRationalLamination
namespace GeneralMultibrot.ActualRelativeProtectedMarkPiece
set_option maxHeartbeats 4000000


/-- Genuine paired normalized component comparison separating a
protected future mark from the critical point, for any true
co-landing preimage pair in the normalized puzzle. -/
theorem actual_relative_protected_mark_pair_components {d n q m h r k p:ℕ} (hd:2≤d) (hq:0<q) (hr:0<r)
    {a b x y z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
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
    obtain ⟨z',h1,h2⟩:=(ActualFiniteCutRationalLamination.actual_eventual_lamination_of_indistinguishable hd hN huE hiE ha hb hCut).2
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
    simpa only [criticalOrbit_zero] using actual_shared_ray_pair_criticalOrbit_side hd (Nat.mul_pos S.base.hn hq)
      ha hb hCut hAB hB1 hA hB hA' hB' hAphase hBphase 0
  have hSideZ:z∈gapSector hd a (M.za i) A B↔w∈gapSector hd b (M.zb i) A B:=by
    simpa [orbitPoint] using actual_protected_eventual_mark_preimage_side hd hr (Nat.mul_pos S.base.hn hq)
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


/-- Complete relative model graph component membership of a
protected future marked point, using every anchored co-landing pair
of the common genuine complete graph. -/
theorem actual_protected_mark_relative_graph_membership {d n q m h r k p:ℕ} (hd:2≤d) (hq:0<q) (hr:0<r)
    {a b x y z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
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
    exact (actual_relative_protected_mark_pair_components hd hq hr ha hb hCut M hPer hx hu hzP hnp hz hw hzL hwL
      hNe (hBase i).symm).1 (hy i hi)
  · intro hy i hi
    have hNe:i≠base i:=(Finset.mem_filter.1 hi).2
    exact (actual_relative_protected_mark_pair_components hd hq hr ha hb hCut M hPer hx hu hzP hnp hz hw hzL hwL
      hNe (hBase i).symm).2 (hy i hi)

/-- Full genuine relative model critical-piece incidence for every
protected higher eventual mark, for ANY positive cap heights. -/
theorem actual_protected_mark_relative_piece_membership {d n q m h r k p:ℕ} (hd:2≤d) (hq:0<q) (hr:0<r)
    {a b x y z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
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
  have hComp:=actual_protected_mark_relative_graph_membership hd hq hr ha hb hCut M hX hPer hx hu hzP hnp hz hw hzL hwL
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

end GeneralMultibrot.ActualRelativeProtectedMarkPiece
