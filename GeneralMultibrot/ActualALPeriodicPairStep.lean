/- One exact physical normalized-model periodic rank/geometric
step. The chosen rank lift selects a true child-petal inverse;
the old fixed horizontal family remains the same. The genuine
AL one-step invariant splice and exact whole-cover marked
geodesic re-pick preserve avoidance, then a radial-first
rank slide preserves the crossing decrease. There is no
additional blanket assumption of a periodic full bush inverse.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALPeriodicPairState
public import GeneralMultibrot.CanonicalActualSewnSmallGapEndpoint

@[expose] public section
open Set Filter Topology Function Complex unitInterval Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualALStageFineSetup GeneralMultibrot.ActualALStageRegistry
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualALPhysicalInvariantTransport
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
open GeneralMultibrot.ActualPhaseARelativeAttachment (ReturnGeom)
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 6200000

theorem actual_AL_full_injective_gap {Y:Set ℂ}{p q:ℂ}(γ:Path p q)
    (hp:p∉Y)(hq:q∉Y)(hpq:p≠q)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈Y)(hI:InjOn γ (Ioo (0:I) 1)):
    Injective γ:=by
  intro s t he
  by_cases hs:s∈Ioo (0:I) 1
  · by_cases ht:t∈Ioo (0:I) 1
    · exact hI hs ht he
    · have ht':t=0∨t=1:=by
        by_contra hn;push_neg at hn
        exact ht ⟨lt_of_le_of_ne t.2.1 (Ne.symm hn.1),lt_of_le_of_ne t.2.2 hn.2⟩
      have hz:=hγ s hs
      rcases ht' with rfl|rfl
      · exact False.elim (hp (by simpa [he] using hz))
      · exact False.elim (hq (by simpa [he] using hz))
  · by_cases ht:t∈Ioo (0:I) 1
    · have hs':s=0∨s=1:=by
        by_contra hn;push_neg at hn
        exact hs ⟨lt_of_le_of_ne s.2.1 (Ne.symm hn.1),lt_of_le_of_ne s.2.2 hn.2⟩
      have hz:=hγ t ht
      rcases hs' with rfl|rfl
      · exact False.elim (hp (by simpa [←he] using hz))
      · exact False.elim (hq (by simpa [←he] using hz))
    · have hs':s=0∨s=1:=by
        by_contra hn;push_neg at hn
        exact hs ⟨lt_of_le_of_ne s.2.1 (Ne.symm hn.1),lt_of_le_of_ne s.2.2 hn.2⟩
      have ht':t=0∨t=1:=by
        by_contra hn;push_neg at hn
        exact ht ⟨lt_of_le_of_ne t.2.1 (Ne.symm hn.1),lt_of_le_of_ne t.2.2 hn.2⟩
      rcases hs' with rfl|rfl <;> rcases ht' with rfl|rfl <;> try rfl
      · exact False.elim (hpq (by simpa using he))
      · exact False.elim (hpq (by simpa using he.symm))

theorem actual_AL_periodic_pair_step {d p q j:ℕ}(hd:2≤d)(hq:2≤q)(hp:3≤p)(hj:j<p*q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H)
    {X:Set ℂ}(hXC:IsClosed (oldCuts d hd c X))(hXB:BijOn (criticalIter d c) X X)(hcX:c∉X)
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))(O:ReturnGeom Lold)(R:ReturnGeom L)
    (hSub:littleFill L⊆littleFill Lold)(S₀:CellSystem hd c H Lold X)
    (N:CellSystem hd c H L (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (St:StageStep hd c H L N.y (⟨p-1,by omega⟩:Fin p))
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:StagePhysicalRegistry St A B)(hPhase:G.phaseMap=finePhase St){bs bt:ℕ}
    (hBound:∀i,G.num i≤bs)(hNum:∀i,0<G.num i)
    (OA:OuterGreenMark hd c (H/(d:ℝ)) (A.P none) (A.h none))
    (OB:OuterGreenMark hd c H (B.P none) (B.h none))
    (hCut:∀i,Disjoint (actualFlower L i) (oldCuts d hd c X))
    (F:Finset (IntrinsicClass B.P B.h bt))
    (hEss:∀x∈F,InnerEssentialClass (optionMarkNum G.targetNum) (optionMarkList G.targetR) x)
    (hReal:∀x∈F,PhysicalALRealizes (P:=B.P) (h:=B.h) (Q:=A.P) (k:=A.h) (b:=bt) (b':=bs)
      (paddedLo (optionMarkNum G.targetNum) (optionMarkList G.targetR))
      (paddedHi (optionMarkNum G.targetNum) (optionMarkList G.targetR))
      (paddedLo (optionMarkNum G.num) (optionMarkList G.r))
      (paddedHi (optionMarkNum G.num) (optionMarkList G.r))
      (U:={z|greenPotential d c z<H/(d:ℝ)}) (F:=criticalIter d c)
      (show ContinuousOn (criticalIter d c) _ from by unfold criticalIter;fun_prop)
      (stagePeriodic L) (stageFine St) (stageFineCusps St) x (F:Set _))
    {Bad:Set ℂ}(hBC:stageCoarseCusps St⊆Bad)(hBF:stageFineCusps St⊆Bad)
    (Fix:FixedHorizontalFamily B.S (optionMarkNum G.targetNum) (optionMarkList G.targetR)
      (option_marks_strict G.targetLt) (option_marks_turn G.targetPer) none F Bad)
    (P₀:PeriodicPairState St B X Bad (fun k:↥F=>(Fix.C k).γ.toContinuousMap) (j+1)):
    ∃P₁:PeriodicPairState St B X Bad (fun k:↥F=>(Fix.C k).γ.toContinuousMap) j,
      P₁.cuts.card≤P₀.cuts.card∧(j=0→d*P₁.cuts.card≤P₀.cuts.card):=by
  classical
  have hp0:0<p:=by omega
  have hq0:0<q:=by omega
  obtain ⟨hNew,hNY⟩:=actual_next_state_anchor hd hq hy Lold L S₀ N
  have hTwo:=@actual_AL_stage_coarse_num_two d d p q hd hq hp c y hc hy H X Lold L O R hSub S₀ N St A B G
  obtain ⟨Q,hQ,hQd⟩:=actual_AL_paired_periodic_small_lift hd hp0 hq0 hj hc.1 hH hXB hcX L R St A B G hPhase OA
    P₀.α P₀.β P₀.sameLow P₀.sameHigh P₀.rank P₀.geom P₀.petal P₀.coarse P₀.cutFree P₀.cap P₀.capFree
    P₀.rankPhys P₀.geomPhys P₀.simple P₀.cuts P₀.cutExact
  have hOldNo:P₀.x∉stageCoarseCusps St:=fun h=>P₀.safe (hBC h)
  have hOldFlower:P₀.x∈stagePeriodic L:=mem_iUnion.2 ⟨P₀.i,P₀.coarse⟩
  obtain ⟨w,ρ,C,hw,hwCut,hNewSimple,hCE,hCs,hRank,hGeom,hFNo,hFOut,hIm⟩:=
    actual_AL_paired_outer_stage hc.1 hH St A B Q hOldFlower hOldNo
  let rank:=Q.rank'.trans ρ
  let geom:=Q.geom'.trans ρ
  let η:=geom.extend
  have hηc:Continuous η:=geom.continuous_extend
  have hη0:η 0∈stagePeriodic L:=by
    unfold η
    rw [Path.extend_zero]
    exact mem_iUnion.2 ⟨Q.i,Q.coarse⟩
  have hηNo:η 0∉stageFineCusps St:=by simpa [η,Path.extend_zero] using hFNo
  have hηOut:∀t∈Ioc (0:ℝ) 1,η t∉stageFine St:=by
    intro t ht;rw [show η t=geom ⟨t,ht.1.le,ht.2⟩ from Path.extend_apply _ ⟨ht.1.le,ht.2⟩]
    exact hFOut _ ht.1
  have hImage:η '' Icc (0:ℝ) 1=geom '' univ:=by
    ext z;constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,mem_univ _,(Path.extend_apply _ ht).symm⟩
    · rintro ⟨t,_,rfl⟩
      exact ⟨(t:ℝ),t.2,Path.extend_apply _ t.2⟩
  have hRef:∀x∈F,∃δ:C(I,ℂ),actualIntrinsicPathRep
      (paddedLo (optionMarkNum G.targetNum) (optionMarkList G.targetR))
      (paddedHi (optionMarkNum G.targetNum) (optionMarkList G.targetR)) x δ∧
      δ 0∉stageCoarseCusps St∧δ 1∉stageCoarseCusps St∧
      ∀t∈Ioo (0:I) 1,δ t∉(criticalIter d c) '' (η '' Icc 0 1):=by
    intro x hx
    let k:↥F:=⟨x,hx⟩
    refine ⟨(Fix.C k).γ.toContinuousMap,Fix.rep k,?_,?_,?_⟩
    · simpa using fun h=>Fix.aSafe k (hBC h)
    · simpa using fun h=>Fix.cSafe k (hBC h)
    · intro t ht he
      have hY':(Fix.C k).γ t∈stageY L H:=(Fix.C k).interior t ht
      rw [hImage] at he
      have hI:=hIm ⟨he,hY'⟩
      exact disjoint_left.1 (P₀.avoid k) hI ⟨t,ht,rfl⟩
  have hAvoid:=actual_AL_stage_invariant_splice hd hq hp hc hy hH Lold L O R hSub S₀ N St A B G hBound hNum
    F hEss hReal η hηc hη0 hηNo hηOut hRef
  obtain ⟨V⟩:=@actual_AL_stage_avoidance_geometry d d p q hd hq hp c y hc hy H hH X Lold L O R hSub S₀ N St A B η hηc hη0 hηNo hηOut
  have hNoC:Q.x∉stageCoarseCusps St:=by
    intro he
    have hF':=actual_AL_stage_coarse_cusp_forward St hNew he
    rw [←Q.rank'.source,Q.rankMap 0,P₀.rank.source] at hF'
    exact hOldNo hF'
  obtain ⟨α,β,k,n,hαSide,hβSide,hSame,hαP,hβP⟩:=
    actual_AL_stage_paired_coarse hc.1 hH St A B G hNum hTwo OB V Q ρ hw hFNo hNoC hRank
  have hYIn:stageY L H⊆{z:ℂ|greenPotential d c z<H}:=diff_subset
  have hYB:IsBounded (stageY L H):=St.oldBound.subset hYIn
  have hAvoid':∀x:↥F,actualIntrinsicProperTest
      (paddedLo (optionMarkNum G.targetNum) (optionMarkList G.targetR))
      (paddedHi (optionMarkNum G.targetNum) (optionMarkList G.targetR)) x.val
      (fun _ z=>z∉geom '' Ioo (0:I) 1):=by
    intro x
    have hT:actualIntrinsicProperTest _ _ x.val (fun _ z=>z∈stageAvoid L H η):=
      (actual_intrinsic_proper_test_avoid_iff _ _ x.val _).2 (hAvoid x.val x.property)
    cases x with
    | mk v hv=>
      cases v with
      | inl v=>
        obtain ⟨D,hD,γ,hγ,hP,hfar⟩:=hT
        exact ⟨D,hD,γ,hγ,fun t ht h=> (hP t ht).2 (hImage.symm ▸ image_mono (subset_univ _) h),hfar⟩
      | inr v=>
        obtain ⟨m,γ,hγ0,hγ1,hP⟩:=hT
        exact ⟨m,γ,hγ0,hγ1,fun t ht h=>(hP t ht).2 (hImage.symm ▸ image_mono (subset_univ _) h)⟩
  have hInner:∀x:↥F,none≠(Fix.J x).first.e∧none≠(Fix.J x).last.e:=fun x=>
    let h:=actual_AL_intrinsic_pair_inner_names B.S (optionMarkNum G.targetNum) (optionMarkList G.targetR)
      (option_marks_strict G.targetLt) (option_marks_turn G.targetPer) none (Fix.J x) (hEss x.val x.property).1
    ⟨Ne.symm h.1,Ne.symm h.2⟩
  have hFin:{t:I|t∈Ioo (0:I) 1∧B.P (some Q.i) (α.path t)∈oldCuts d hd c X}.Finite:=
    C.finite_toSet.subset (fun t ht=>(hCs t).2 (hαP t ht.1 ▸ ht.2))
  obtain ⟨x,hx,α',β',rank',geom',hLow,hHigh,hHigh',hSide,hR',hG',hI,hFin',hCount,hDis,hRad⟩:=
    actual_AL_repick_paired_vertical hd hc.1 hH St.oldHoles.openDomain hYB hYIn hXC (hCut Q.i)
      B.S (optionMarkNum G.targetNum) (optionMarkList G.targetR) (option_marks_strict G.targetLt) (option_marks_turn G.targetPer)
      none Fix (by simp:some Q.i≠none) rfl OB hInner k n α β hαSide hβSide hSame.symm rank geom hw
      hαP hβP hNewSimple hFin hAvoid'
  have hRadStrip:Tendsto (fun t:ℝ=>(((α'.path 0).re):ℂ)+t*Complex.I) (𝓝[>] (0:ℝ))
      (𝓝[S (B.h (some Q.i))] (((α'.path 0).re):ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((by fun_prop:Continuous (fun t:ℝ=>(((α'.path 0).re):ℂ)+t*Complex.I)).tendsto 0).mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT (B.S.pos _)] with t ht
      simpa [S] using ht
  have hxK:=actual_completed_low_limit_mem_island (St.oldCompact Q.i) (B.S.af (some Q.i)) (by simp) hRadStrip hRad
  have hxNo:x≠(criticalIter d c)^[Q.i.val] N.y:=fun he=>hx (hBC (mem_iUnion.2 ⟨Q.i,he⟩))
  have hQNo:Q.x≠(criticalIter d c)^[Q.i.val] N.y:=fun he=>hNoC (mem_iUnion.2 ⟨Q.i,he⟩)
  have hqOut:w∉actualFlower L Q.i:=fun hw'=>hH.ne' (hw.symm.trans (greenPotential_zero_of_mem_filled hd (St.oldGlobal Q.i hw')))
  -- use exact given consecutive interval rather than any independently chosen side.
  have hCC:=GeneralMultibrot.CanonicalActualConsecutivePaddedMarks.actual_padded_interval_consecutive (b:=G.targetNum Q.i) (fun _:Unit=>G.targetNum Q.i)
    (fun _=>G.targetR Q.i) (fun _=>G.targetLt Q.i) (fun _=>G.targetPer Q.i)
    (M:=fun _=>actualRealRayMarks hd c (coarseMarkSet St Q.i) (B.refl Q.i))
    (fun _=>G.allTargetMarks Q.i) (e:=()) (u:=k) (n:=n) (x:=(α.path 0).re)
    (by simpa [paddedLo,paddedHi,k.isLt] using hαSide)
  have hFree':Disjoint (actualRealRayMarks hd c {(criticalIter d c)^[Q.i.val] N.y} (B.refl Q.i))
      (Ioo (G.targetR Q.i k+n) (G.targetR Q.i (k.val+1)+n)):=
    by simpa [coarseMarkSet,paddedLo,paddedHi,k.isLt] using hCC.2.2.symm
  have hPetal:=actual_AL_repick_preserves_periodic_child hd hq hp0 hj hc hNew Lold L O R hSub hNY
    N.gap.1 N.phaseFixed N.phaseMinimal Q.i St.oldHoles.disj (St.oldGlobal Q.i)
    (Y:=stageY L H) (fun z hz he=>hz.2 (mem_iUnion.2 ⟨Q.i,he⟩)) (B.ext Q.i) (B.refl Q.i) (B.S.af (some Q.i))
    rank geom' Q.petal Q.coarse hxK hQNo hxNo hqOut α β' hαP hG' hFree' hαSide
    (by rw [←hLow];exact hSide)
  have hxCut:x∉oldCuts d hd c X:=fun he=>disjoint_left.1 (hCut Q.i) hxK he
  have hNewOut:∀t∈Ioo (0:I) 1,geom' t∈stageY L H:=by
    intro t ht;rw [hG' t ht];exact (B.S.af (some Q.i)).maps (β'.interior t ht)
  have hxOut:x∉stageY L H:=fun he=>he.2 (mem_iUnion.2 ⟨Q.i,hxK⟩)
  have hwOut:w∉stageY L H:=fun he=>(lt_irrefl H) (hw ▸ he.1)
  have hxw:x≠w:=fun he=>hqOut (he ▸ hxK)
  have hSimple:=actual_AL_full_injective_gap geom' hxOut hwOut hxw hNewOut hI
  let C':=hFin'.toFinset
  have hC':∀t,t∈C'↔rank' t∈oldCuts d hd c X:=by
    intro t;rw [Set.Finite.mem_toFinset]
    constructor
    · exact And.right
    · intro he
      have h0:t≠0:=fun h=>hxCut (by simpa [h] using he)
      have h1:t≠1:=fun h=>hwCut (by simpa [h] using he)
      exact ⟨⟨lt_of_le_of_ne t.2.1 h0.symm,lt_of_le_of_ne t.2.2 h1⟩,he⟩
  have hCC':C'.card≤C.card:=by
    rw [←Set.ncard_eq_toFinset_card _ hFin']
    exact hCount.trans (by
      rw [←Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun t ht=>(hCs t).2 (hαP t ht.1 ▸ ht.2)) C.finite_toSet)
  let P₁:PeriodicPairState St B X Bad (fun k:↥F=>(Fix.C k).γ.toContinuousMap) j:=
    ⟨Q.i,x,w,rank',geom',α',β',hLow,hHigh.trans hHigh'.symm,hR',hG',hPetal,hxK,hx,hxCut,hw,hwCut,hSimple,hDis,C',hC'⟩
  have hRankCount:P₁.cuts.card≤Q.cuts.card:=by change C'.card≤Q.cuts.card;rw [←hCE];exact hCC'
  exact ⟨P₁,hRankCount.trans hQ,fun h=> (Nat.mul_le_mul_left d hRankCount).trans (hQd h)⟩

end GeneralMultibrot.ActualALMeasuredSelection
