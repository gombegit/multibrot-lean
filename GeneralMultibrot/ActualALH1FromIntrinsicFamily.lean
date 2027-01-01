/- Actual H1 from the finite invariant intrinsic family in the
same normalized Phase-A model, with no model width or assumed
cut-avoiding horizontal representative. The fixed whole horizontal
family is constructed once. Rank descent, critical division,
prescribed all-gate transport, whole-interval nonseparation of each
actual lifted standard line, and genuine collar completion all
operate on those very same proper classes. Recovered source only;
fresh kernel verification is still required. -/
module
public import GeneralMultibrot.ActualALActualGateStarRepresentative
public import GeneralMultibrot.ActualALInitialPeriodicPair
public import GeneralMultibrot.ActualALPeriodicPairTermination
public import GeneralMultibrot.CanonicalActualInversePhysicalCompletion

@[expose] public section
open Set Filter Topology Complex Function unitInterval Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualALStageFineSetup GeneralMultibrot.ActualALStageRegistry
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.ActualALPhysicalInvariantTransport
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
open GeneralMultibrot.ActualDynamicalRayOrder (phaseAngle)
open GeneralMultibrot.ActualPhaseAStarPathClassification (actualStarDisk)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.PolynomialCovering (criticalIter_zero)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 7800000

theorem actual_AL_stage_finite_bad {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{L:LittleReturn d c (p*q)}
    {a:ℂ}{i₀:Fin p}(St:StageStep hd c H L a i₀):
    (stageCoarseCusps St∪stageFineCusps St).Finite:=by
  have hCoarse(i:Fin p):(coarseMarkSet St i).Finite:=finite_singleton _
  have hFine(i:Fin (1+d*(p-1))):(fineMarkSet St i).Finite:=by
    exact (actual_full_criticalIter_finite_fiber hd c ((criticalIter d c)^[(finePhase St i).val] a)).subset inter_subset_right
  exact (finite_iUnion hCoarse).union (finite_iUnion hFine)

theorem actual_AL_old_stage_cycle {d p:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈RepellingInfinite d){H:ℝ}{L:LittleReturn d c p}{X:Set ℂ}
    (C:CellSystem hd c H L X):
    (∀x∈X,∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖)∧
    X⊆filledJuliaSet d c∧BijOn (criticalIter d c) X X∧c∉X∧
    IsClosed (oldCuts d hd c X):=by
  have hp:0<p:=by have h:=C.smaller;omega
  have hOld(x:ℂ)(hx:x∈X):∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖:=by
    obtain ⟨n,hn,hP⟩:=C.oldPeriods x hx
    exact ⟨n,hP,hc.2.1 _ _ hP.periodic⟩
  have hFill:X⊆filledJuliaSet d c:=by
    intro x hx
    obtain ⟨n,hN,_⟩:=hOld x hx
    exact periodicPoint_bounded_orbit hN.periodic
  let f:=criticalIter d c
  have hI:InjOn f X:=by
    intro x hx y hy he
    have h:=congrArg (f^[p-1]) he
    have hP:(p-1).succ=p:=by omega
    rw [←Function.iterate_succ_apply,←Function.iterate_succ_apply,hP] at h
    exact ((C.oldFullReturn x hx).1.symm.trans h).trans (C.oldFullReturn y hy).1
  have hS:SurjOn f X X:=by
    intro x hx
    refine ⟨(f^[p-1]) x,C.oldMap.iterate (p-1) hx,?_⟩
    rw [←Function.iterate_succ_apply' f (p-1) x,show (p-1).succ=p by omega]
    exact (C.oldFullReturn x hx).1
  have hcX:c∉X:=by
    intro h
    obtain ⟨n,hP,_⟩:=hOld c h
    have hper:orbitPoint d c (orbitPoint d c c 0) n=orbitPoint d c c 0:=by simpa [orbitPoint] using hP.periodic.2
    exact (critical_orbit_cannot_meet_preperiodic hc hP.1 hper 1)
      (by simp [criticalOrbit,criticalIter_zero (by omega:d>0)])
  exact ⟨hOld,hFill,⟨C.oldMap,hI,hS⟩,hcX,oldCuts_isClosed hd hc.1 C.oldFinite hOld⟩

theorem actual_AL_marked_whole_fixed_reference {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){b:ℕ}(l u:ι→Fin b→ℝ)
    (D:SideDatum P h b)(δ:C(I,ℂ))
    (hRep:actualIntrinsicPathRep l u (Sum.inl (Quotient.mk (actualSideSetoid P h b) D)) δ):
    ∃β:ProperIdealPath (h D.arc.e) 0 (h D.arc.e) univ D.arc.J,
      ∀t∈Ioo (0:I) 1,P D.arc.e (β.path t)=δ t:=by
  obtain ⟨E,hEq,α,hα0,hαP,y,hy,hFar⟩:=hRep
  obtain ⟨ζ,hζ0,hζP,v,hv,hζFar⟩:=actual_AL_pin_proper_nontrivial H l u D E
    (Quotient.exact hEq.symm) α hα0 hy hFar
  obtain ⟨r,_,_,hr,hInv,_⟩:=actual_far_boundary_both H D.arc
  have he:=actual_proper_far_coordinate_eq (a:=D.arc) hInv ζ hζFar
  have hJ:(ζ.path 1).re∈D.arc.J:=by rw [he];simpa using hr (mem_univ v)
  let β:ProperIdealPath (h D.arc.e) 0 (h D.arc.e) univ D.arc.J:=
    ⟨ζ.path,ζ.interior,ζ.start,⟨hJ,ζ.finish.2⟩⟩
  exact ⟨β,fun t ht=>(hζP t ht).trans (hαP t ht)⟩

theorem actual_AL_H1_from_intrinsic_family {d p q:ℕ}(hd:2≤d)(hq:2≤q)(hp:3≤p)
    {c a y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    {H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))(Lc:LittleReturn d a q)
    (O:ReturnGeom Lold)(R:ReturnGeom L)(hSub:littleFill L⊆littleFill Lold)
    (S₀:CellSystem hd c H Lold X)
    (N:CellSystem hd c H L (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hyK:y∈littleFill L)
    {J:ℂ→ℂ}{V₀:Set ℂ}(T:HybridGeom (a:=a) Lold J V₀)(hChildImg:J '' littleFill L=littleFill Lc)
    {u v:ℝ}(hu:u∈landingAngles d hd c y)(hv:v∈landingAngles d hd c y)(hNe:phaseAngle u≠phaseAngle v)
    (huP:(phaseAngle u)^(d^(p*q))=phaseAngle u)
    (huM:∀k:ℕ,0<k→(phaseAngle u)^(d^k)=phaseAngle u→p*q≤k)
    (St:StageStep hd c H L N.y (⟨p-1,by omega⟩:Fin p))
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:StagePhysicalRegistry St A B)(hPhase:G.phaseMap=finePhase St){bs bt:ℕ}
    (hBound:∀i,G.num i≤bs)(hNum:∀i,0<G.num i)
    (C:∀i:Fin p,CutCell hd c X (cell d hd c X H (S₀.sample i)) (actualFlower L i) H)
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
    (δ:↥F→C(I,ℂ))
    (hRep:∀k:↥F,actualIntrinsicPathRep (paddedLo (optionMarkNum G.targetNum) (optionMarkList G.targetR))
      (paddedHi (optionMarkNum G.targetNum) (optionMarkList G.targetR)) k.val (δ k))
    (hδI:∀k,InjOn (δ k) (Ioo (0:I) 1))
    (hδ0:∀k,δ k 0∈stagePeriodic L)(hδ1:∀k,δ k 1∈stagePeriodic L)
    (hδDis:∀k l,Disjoint (δ k '' Ioo (0:I) 1) (δ l '' Ioo (0:I) 1)∨
      δ k '' Ioo (0:I) 1=δ l '' Ioo (0:I) 1):
    ∀k:↥F,∀D:SideDatum B.P B.h bt,k.val=Sum.inl (Quotient.mk (actualSideSetoid B.P B.h bt) D)→
      ∃i₀ i₁:Fin p,D.arc.e=some i₀∧D.arc.f=some i₁∧
      ∃ζ:ProperIdealPath (B.h D.arc.e) 0 (B.h D.arc.e) univ D.arc.J,∃ξ:C(I,ℂ),
        ξ 0∈actualFlower L i₀∧ξ 1∈actualFlower L i₁∧
        (∀t∈Ioo (0:I) 1,B.P D.arc.e (ζ.path t)=ξ t)∧
        ∃!x:↥X,(∀t∈Ioo (0:I) 1,ξ t∈actualStarDisk S₀ C x)∧
          (∃j:Fin (C i₀).m,((C i₀).b j:ℂ)=x.1)∧(∃j:Fin (C i₁).m,((C i₁).b j:ℂ)=x.1):=by
  classical
  have hp0:0<p:=by omega
  have hq0:0<q:=by omega
  have hHd:0<H/(d:ℝ):=div_pos hH (by positivity)
  obtain ⟨hOld,hXfill,hXB,hcX,hXC⟩:=actual_AL_old_stage_cycle hd hc S₀
  have hGeo:=actual_state_next_flowers hd hq hc hy hH Lold L O R S₀ N hSub
  have hKX(i:Fin p):Disjoint (actualFlower L i) X:=(hGeo i).2.2.2.2.1
  have hCut(i:Fin p):Disjoint (actualFlower L i) (oldCuts d hd c X):=by
    refine disjoint_left.2 (fun z hz he=>?_ )
    have hCell:=connectedComponentIn_subset _ _ ((hGeo i).2.2.2.2.2.2 hz)
    exact hCell (Or.inl he)
  have hNumT:∀i,0<G.targetNum i:=fun i=>by
    have h:=@actual_AL_stage_coarse_num_two d d p q hd hq hp c y hc hy H X Lold L O R hSub S₀ N St A B G i
    omega
  obtain ⟨OA⟩:=actual_AL_outer_green_reflection hd hc.1 hHd (show stageZ St⊆{z|greenPotential d c z<H/(d:ℝ)} from diff_subset) (A.S.af none)
  obtain ⟨OB⟩:=actual_AL_outer_green_reflection hd hc.1 hH (show stageY L H⊆{z|greenPotential d c z<H} from diff_subset) (B.S.af none)
  let Bad:=stageCoarseCusps St∪stageFineCusps St
  have hBad:Bad.Finite:=actual_AL_stage_finite_bad St
  have hBC:stageCoarseCusps St⊆Bad:=subset_union_left
  have hBF:stageFineCusps St⊆Bad:=subset_union_right
  have hYB:IsBounded (stageY L H):=St.oldBound.subset diff_subset
  obtain ⟨Fix⟩:=actual_AL_fixed_horizontal_family B.S
    (optionMarkNum G.targetNum) (optionMarkList G.targetR) (option_marks_strict G.targetLt) (option_marks_turn G.targetPer)
    none hYB F (fun x hx=>(hEss x hx).2) δ hRep hδI
    (fun k he=>he.2 (hδ0 k)) (fun k he=>he.2 (hδ1 k)) hδDis hBad
  let γ:=fun k:↥F=>(Fix.C k).γ.toContinuousMap
  obtain ⟨n,hn,⟨P⟩⟩:=actual_AL_initial_periodic_pair hc.1 hp0 hq0 hH St A B G hNumT OB
    S₀.oldFinite hOld hXfill hKX hCut F hEss Fix
  have hStep:∀j<p*q,∀U:PeriodicPairState St B X Bad γ (j+1),
      ∃V:PeriodicPairState St B X Bad γ j,V.cuts.card≤U.cuts.card∧(j=0→d*V.cuts.card≤U.cuts.card):=by
    intro j hj U
    exact actual_AL_periodic_pair_step hd hq hp hj hc hy hH hXC hXB hcX
      Lold L O R hSub S₀ N St A B G hPhase hBound hNum OA OB hCut F hEss hReal hBC hBF Fix U
  obtain ⟨P₁,hZero⟩:=actual_AL_periodic_pair_cycle_termination hp0 hq0 R hStep hn P 1 (Nat.mul_pos hp0 hq0)
  obtain ⟨Q,_,_,_⟩:=actual_AL_zero_pair_gate_start hc.1 St A B G hNumT hBC P₁ hZero
  have hPr:PrescribedStep (St:=St) (A:=A) (B:=B) (G:=G) (X:=X) (Bad:=Bad) (δ:=γ):=by
    intro j hj V θ x α hx hMap ρ hρ
    exact actual_AL_prescribed_gate_step hd hq hp hj hc hy hH hXC hXB Lold L O R hSub S₀ N St A B G
      hPhase hBound hNum OA OB hCut F hEss hReal hBC hBF Fix V θ α hx hMap ρ hρ
  intro k D hk
  have hInner:InnerMarkedClass k.val:=(hEss k.val k.property).1
  rw [hk] at hInner
  obtain ⟨E,hE,hEe,hEf⟩:=hInner
  have hEq:=Quotient.exact hE
  have hDe:D.arc.e≠none:=by rw [←hEq.1];exact hEe
  have hDf:D.arc.f≠none:=by rw [←hEq.2.1];exact hEf
  obtain ⟨i₀,he⟩:=Option.ne_none_iff_exists'.mp hDe
  obtain ⟨i₁,hf⟩:=Option.ne_none_iff_exists'.mp hDf
  have hRp:actualIntrinsicPathRep (paddedLo (optionMarkNum G.targetNum) (optionMarkList G.targetR))
      (paddedHi (optionMarkNum G.targetNum) (optionMarkList G.targetR)) k.val (γ k):=Fix.rep k
  rw [hk] at hRp
  obtain ⟨β₀,hβ₀⟩:=actual_AL_marked_whole_fixed_reference B.S
    (paddedLo (optionMarkNum G.targetNum) (optionMarkList G.targetR))
    (paddedHi (optionMarkNum G.targetNum) (optionMarkList G.targetR)) D (γ k) hRp
  have hEach:∀(i:Fin p)(j:Fin (C i).m),
      ∃D' E':Arc B.P B.h,D'.Eqv E'∧D'.f=none∧D'.e≠none∧
      ∃α:ProperIdealPath (B.h D'.e) 0 (B.h D'.e) univ D'.J,
      ∃β:ProperIdealPath (B.h E'.e) 0 (B.h E'.e) univ E'.J,
      (B.P D'.e∘α.path) '' Ioo (0:I) 1=(C i).R '' cutStrip (C i).h ((C i).r j)∧
      InjOn (B.P E'.e∘β.path) (Ioo (0:I) 1)∧
      Disjoint ((B.P D.arc.e∘β₀.path) '' Ioo (0:I) 1) ((B.P E'.e∘β.path) '' Ioo (0:I) 1):=by
    intro i j
    obtain ⟨θ,hθ,V,hVi,hVz⟩:=actual_AL_stage_all_gate_references hd hq hp hc hy hH Lold L Lc O R S₀ hSub hyK T hChildImg
      hu hv hNe huP huM St A B G hPr Q i ((C i).gate j)
    let j':Fin (C V.i).m:=hVi.symm ▸ j
    have hTransfer (l:Fin p) (hl:l=i):
        let k':Fin (C l).m:=hl.symm ▸ j
        θ∈Ioo ((C l).gate k').1.1 ((C l).gate k').1.2 ∧
          (C l).R '' cutStrip (C l).h ((C l).r k'.val)=(C i).R '' cutStrip (C i).h ((C i).r j):=by
      subst l
      exact ⟨hθ,rfl⟩
    obtain ⟨hθ',hTrace'⟩:=hTransfer V.i hVi
    obtain ⟨D',E',heD,hfD,heE,hfE,hDE,α,β,αP,hαI,hαTrace,hαP,hβP⟩:=
      actual_AL_standard_gate_arc_comparison hd hq hc hy hH Lold L O R hSub S₀ N St A B G OB C V j' hθ' hVz
    have hTrace:(B.P D'.e∘α.path) '' Ioo (0:I) 1=(C i).R '' cutStrip (C i).h ((C i).r j):=by
      have hImg:(B.P D'.e∘α.path) '' Ioo (0:I) 1=αP '' Ioo (0:I) 1:=
        image_congr (fun t ht=>hαP t ht)
      rw [hImg,hαTrace]
      exact hTrace'
    have hI:InjOn (B.P E'.e∘β.path) (Ioo (0:I) 1):=by
      intro s hs t ht he
      exact V.simple (by simpa only [Function.comp_apply,hβP s hs,hβP t ht] using he)
    have hDis:Disjoint ((B.P D.arc.e∘β₀.path) '' Ioo (0:I) 1) ((B.P E'.e∘β.path) '' Ioo (0:I) 1):=by
      rw [show (B.P D.arc.e∘β₀.path) '' Ioo (0:I) 1=γ k '' Ioo (0:I) 1 from image_congr (fun t ht=>hβ₀ t ht),
        show (B.P E'.e∘β.path) '' Ioo (0:I) 1=V.geom '' Ioo (0:I) 1 from image_congr (fun t ht=>hβP t ht)]
      exact (V.avoid k).symm
    exact ⟨D',E',hDE,hfD,by rw [heD];simp,α,β,hTrace,hI,hDis⟩
  obtain ⟨ζ,ξ,hξ0,hξ1,hξ,hStar⟩:=actual_AL_gate_star_representative hd hq hc hy hH Lold L O R S₀ N hSub C B D.arc he hf β₀ hEach
  exact ⟨i₀,i₁,he,hf,ζ,ξ,hξ0,hξ1,hξ,hStar⟩

end GeneralMultibrot.ActualALMeasuredSelection
