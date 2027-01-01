/- One true prescribed inverse-branch gate state step.
Unlike rank descent, the new reference is exactly the
caller-specified physical inverse access and its own
prescribed scaled external ray. The other representative is
chosen in its actual marked covering sheet, shifted back to
the true periodic coarse host and re-picked while the reference
remains unchanged. Thus the selected gate and its exact outer
point cannot be replaced by a different minimizing branch.
Recovered source awaiting fresh Lean testing. -/
module
public import GeneralMultibrot.ActualALPrescribedGateState
public import GeneralMultibrot.ActualALPeriodicPairStep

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
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
noncomputable section
open GeneralMultibrot.ActualPeriodicLiftCrossingCount (old_cut_forward)
open GeneralMultibrot.ActualPhaseARelativeAttachment (ReturnGeom)
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 6500000

theorem actual_AL_prescribed_gate_step {d p q j:ℕ}(hd:2≤d)(hq:2≤q)(hp:3≤p)(hj:j<p*q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H)
    {X:Set ℂ}(hXC:IsClosed (oldCuts d hd c X))(hXB:BijOn (criticalIter d c) X X)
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
    (P₀:PrescribedGatePair St A B G X Bad (fun k:↥F=>(Fix.C k).γ.toContinuousMap) (j+1))
    (θ:ℝ){x:ℂ}(ref:Path x (physicalStrip hd c (H/(d:ℝ),θ)))
    (hPet:x∈(criticalIter d c)^[j] '' littleFill L)
    (hMap:∀t:I,criticalIter d c (ref t)=P₀.ref t)
    (ρ:Path (physicalStrip hd c (H/(d:ℝ),θ)) (physicalStrip hd c (H,θ)))
    (hρ:∀t:I,ρ t=physicalStrip hd c (H/(d:ℝ)+(H-H/(d:ℝ))*(t:ℝ),θ)):
    ∃P₁:PrescribedGatePair St A B G X Bad (fun k:↥F=>(Fix.C k).γ.toContinuousMap) j,
      P₁.x=x∧P₁.z=physicalStrip hd c (H,θ)∧∀t:I,P₁.ref t=(ref.trans ρ) t:=by
  classical
  have hp0:0<p:=by omega
  have hq0:0<q:=by omega
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hHd:0<H/(d:ℝ):=div_pos hH (by positivity)
  have hDH:H/(d:ℝ)<H:=div_lt_self hH hdR
  obtain ⟨hNew,hNY⟩:=actual_next_state_anchor hd hq hy Lold L S₀ N
  have hTwo:=@actual_AL_stage_coarse_num_two d d p q hd hq hp c y hc hy H X Lold L O R hSub S₀ N St A B G
  obtain ⟨i,hi⟩:=actual_AL_periodic_petal_in_coarse hd hp0 hq0 hj L R
  have hx:x∈actualFlower L i:=hi hPet
  have hX:criticalIter d c x=P₀.x:=by simpa using hMap 0
  have hxFine:x∉stageFineCusps St:=by
    intro he
    obtain ⟨u,hu⟩:=mem_iUnion.mp he
    have h:=hu.2
    change criticalIter d c x∈coarseMarkSet St (finePhase St u) at h
    rw [hX] at h
    exact P₀.refNo (mem_iUnion.2 ⟨_,h⟩)
  have hxCoarse:x∉stageCoarseCusps St:=by
    intro he
    exact P₀.refNo (hX ▸ actual_AL_stage_coarse_cusp_forward St hNew he)
  have hSmall:∀t∈Ioo (0:I) 1,ref t∈stageZ St:=by
    intro t ht
    change ref t∈physicalDomain {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St)
    apply St.exactPreimage.ge
    change criticalIter d c (ref t)∈stageY L H
    rw [hMap,P₀.refPhys t ht]
    exact (B.S.af (some P₀.i)).maps (P₀.α.interior t ht)
  have hCutSmall(t:I):ref t∉oldCuts d hd c X:=fun h=>P₀.cutFree t (hMap t ▸ old_cut_forward hd hc.1 hXB.mapsTo h)
  have hρG(t:I):greenPotential d c (ρ t)=H/(d:ℝ)+(t:ℝ)*(H-H/(d:ℝ)):=by
    rw [hρ,physicalStrip_green hd hc.1 (by change 0<H/(d:ℝ)+(H-H/(d:ℝ))*(t:ℝ);linarith[mul_nonneg (sub_nonneg.mpr hDH.le) t.2.1])]
    ring
  have hz:greenPotential d c (physicalStrip hd c (H/(d:ℝ),θ))=H/(d:ℝ):=physicalStrip_green hd hc.1 hHd
  obtain ⟨hv,hRef,hOutside,_⟩:=actual_AL_given_ray_extension hc.1 hH St ref ρ
    (mem_iUnion.2 ⟨i,hx⟩) hz hSmall hρG
  have hθ:phaseAngle θ∉oldPhaseUnion hd c X:=fun he=>
    hCutSmall 1 (ref.target.symm ▸ (actual_old_cut_phase_iff hd hc.1 hHd).2 he)
  have hρCut(t:I):ρ t∉oldCuts d hd c X:=by
    rw [hρ]
    intro he
    apply hθ
    exact (actual_old_cut_phase_iff hd hc.1 (by
      change 0<H/(d:ℝ)+(H-H/(d:ℝ))*(t:ℝ);linarith[mul_nonneg (sub_nonneg.mpr hDH.le) t.2.1])).1 he
  have hRefCut(t:I):(ref.trans ρ) t∉oldCuts d hd c X:=by
    rw [Path.trans_apply]
    split_ifs
    · exact hCutSmall _
    · exact hρCut _
  let η₀:ℝ→ℂ:=(ref.trans ρ).extend
  have hη₀c:Continuous η₀:=(ref.trans ρ).continuous_extend
  have hη₀0:η₀ 0∈stagePeriodic L:=by
    unfold η₀
    rw [Path.extend_zero]
    exact mem_iUnion.2 ⟨i,hx⟩
  have hη₀No:η₀ 0∉stageFineCusps St:=by simpa [η₀,Path.extend_zero] using hxFine
  have hη₀Out:∀t∈Ioc (0:ℝ) 1,η₀ t∉stageFine St:=by
    intro t ht
    rw [show η₀ t=(ref.trans ρ) ⟨t,ht.1.le,ht.2⟩ from Path.extend_apply _ ⟨ht.1.le,ht.2⟩]
    exact hOutside _ ht.1
  obtain ⟨Vref⟩:=@actual_AL_stage_avoidance_geometry d d p q hd hq hp c y hc hy H hH X Lold L O R hSub S₀ N St A B η₀ hη₀c hη₀0 hη₀No hη₀Out
  obtain ⟨b,hb,hbNo,g,hgI,hgM,α',β',hHigh',hα'P,hβ'P,α,β,k,n,hA,hB,hHigh,hαP,hβP⟩:=
    actual_AL_prescribed_reference_inverse hc.1 hH St A B G hPhase hNum hTwo OA OB P₀.α P₀.β P₀.k P₀.n
      P₀.refSide P₀.geomSide P₀.sameHigh P₀.ref P₀.geom P₀.refPhys P₀.geomPhys P₀.coarse
      (fun he=>P₀.geomSafe (hBC he)) P₀.simple i ref ρ hx hxFine hxCoarse hz hv hMap hSmall hRef Vref
  have hgSmall:∀t∈Ioo (0:I) 1,g t∈stageZ St:=by
    intro t ht
    rw [hβ'P t ht]
    exact (A.S.af (some (actualPeriodicHostIndex St i))).maps (β'.interior t ht)
  obtain ⟨_,hGeom,hGeomOut,hSimple⟩:=actual_AL_given_ray_extension hc.1 hH St g ρ
    (mem_iUnion.2 ⟨i,hb⟩) hz hgSmall hρG
  let geom:=g.trans ρ
  let η:=geom.extend
  have hηc:Continuous η:=geom.continuous_extend
  have hη0:η 0∈stagePeriodic L:=by
    unfold η
    rw [Path.extend_zero]
    exact mem_iUnion.2 ⟨i,hb⟩
  have hηNo:η 0∉stageFineCusps St:=by simpa [η,Path.extend_zero] using hbNo
  have hηOut:∀t∈Ioc (0:ℝ) 1,η t∉stageFine St:=by
    intro t ht;rw [show η t=geom ⟨t,ht.1.le,ht.2⟩ from Path.extend_apply _ ⟨ht.1.le,ht.2⟩]
    exact hGeomOut _ ht.1
  have hImage:η '' Icc (0:ℝ) 1=geom '' univ:=by
    ext z;constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,mem_univ _,(Path.extend_apply _ ht).symm⟩
    · rintro ⟨t,_,rfl⟩
      exact ⟨(t:ℝ),t.2,Path.extend_apply _ t.2⟩
  have hIm:=actual_AL_given_ray_image_trace (hd:=hd) hH g ρ P₀.geom
    (mem_iUnion.2 ⟨P₀.i,P₀.geomCoarse⟩) P₀.cap hgM hρG
  have hRef':∀x∈F,∃δ:C(I,ℂ),actualIntrinsicPathRep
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
      exact disjoint_left.1 (P₀.avoid k) (hIm ⟨he,hY'⟩) ⟨t,ht,rfl⟩
  have hAvoid:=actual_AL_stage_invariant_splice hd hq hp hc hy hH Lold L O R hSub S₀ N St A B G hBound hNum
    F hEss hReal η hηc hη0 hηNo hηOut hRef'
  have hAvoid':∀a:↥F,actualIntrinsicProperTest
      (paddedLo (optionMarkNum G.targetNum) (optionMarkList G.targetR))
      (paddedHi (optionMarkNum G.targetNum) (optionMarkList G.targetR)) a.val
      (fun _ z=>z∉geom '' Ioo (0:I) 1):=by
    intro a
    have hT:actualIntrinsicProperTest _ _ a.val (fun _ z=>z∈stageAvoid L H η):=
      (actual_intrinsic_proper_test_avoid_iff _ _ a.val _).2 (hAvoid a.val a.property)
    cases a with
    | mk v hv=>
      cases v with
      | inl v=>
        obtain ⟨D,hD,γ,hγ,hP,hfar⟩:=hT
        exact ⟨D,hD,γ,hγ,fun t ht h=>(hP t ht).2 (hImage.symm ▸ image_mono (subset_univ _) h),hfar⟩
      | inr v=>
        obtain ⟨m,γ,hγ0,hγ1,hP⟩:=hT
        exact ⟨m,γ,hγ0,hγ1,fun t ht h=>(hP t ht).2 (hImage.symm ▸ image_mono (subset_univ _) h)⟩
  have hInner:∀a:↥F,none≠(Fix.J a).first.e∧none≠(Fix.J a).last.e:=fun a=>
    let h:=actual_AL_intrinsic_pair_inner_names B.S (optionMarkNum G.targetNum) (optionMarkList G.targetR)
      (option_marks_strict G.targetLt) (option_marks_turn G.targetPer) none (Fix.J a) (hEss a.val a.property).1
    ⟨Ne.symm h.1,Ne.symm h.2⟩
  have hFin:{t:I|t∈Ioo (0:I) 1∧B.P (some i) (α.path t)∈oldCuts d hd c X}.Finite:=
    finite_empty.subset (fun t ht=>False.elim (hRefCut t (hαP t ht.1 ▸ ht.2)))
  obtain ⟨b',hb',α'',β'',_,geom',hLow,hTop,hTop',hSide,_,hG',hI,_,_,hDis,hRad⟩:=
    actual_AL_repick_paired_vertical hd hc.1 hH St.oldHoles.openDomain (St.oldBound.subset diff_subset) diff_subset
      hXC (hCut i) B.S (optionMarkNum G.targetNum) (optionMarkList G.targetR)
      (option_marks_strict G.targetLt) (option_marks_turn G.targetPer) none Fix
      (by simp:some i≠none) rfl OB hInner k n α β hA hB hHigh.symm (ref.trans ρ) geom hv
      hαP hβP (hSimple hgI) hFin hAvoid'
  have hRadStrip:Tendsto (fun t:ℝ=>(((α''.path 0).re):ℂ)+t*Complex.I) (𝓝[>] (0:ℝ))
      (𝓝[S (B.h (some i))] (((α''.path 0).re):ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((by fun_prop:Continuous (fun t:ℝ=>(((α''.path 0).re):ℂ)+t*Complex.I)).tendsto 0).mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT (B.S.pos _)] with t ht
      simpa [S] using ht
  have hbK:=actual_completed_low_limit_mem_island (St.oldCompact i) (B.S.af (some i)) (by simp) hRadStrip hRad
  have hGeomY:∀t∈Ioo (0:I) 1,geom' t∈stageY L H:=by
    intro t ht;rw [hG' t ht];exact (B.S.af (some i)).maps (β''.interior t ht)
  have hxY:b'∉stageY L H:=fun he=>he.2 (mem_iUnion.2 ⟨i,hbK⟩)
  have hzY:physicalStrip hd c (H,θ)∉stageY L H:=fun he=>hv.not_lt he.1
  have hbne:b'≠physicalStrip hd c (H,θ):=fun he=>hH.ne'
    (hv.symm.trans (he ▸ greenPotential_zero_of_mem_filled hd (St.oldGlobal i hbK)))
  have hGeomI:=actual_AL_full_injective_gap geom' hxY hzY hbne hGeomY hI
  let P₁:PrescribedGatePair St A B G X Bad (fun k:↥F=>(Fix.C k).γ.toContinuousMap) j:=
    ⟨i,x,b',physicalStrip hd c (H,θ),ref.trans ρ,geom',α,β'',k,n,hA,
      (by rw [←hLow];exact hSide),hTop'.symm,hαP,hG',hPet,hx,hbK,hxCoarse,hb',hRefCut,hv,hGeomI,hDis⟩
  exact ⟨P₁,rfl,rfl,fun _=>rfl⟩

end GeneralMultibrot.ActualALMeasuredSelection
