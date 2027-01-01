/- Actual AL6.3 stage-wide one-step invariant splice in the
complete full physical marked system. The invariant family has
only real inner horizontal classes; the outer end remains in
the universal system and is not replaced by a dummy geometry.
All actual fan/host/mark/contact geometry is derived internally.
Reconstructed source pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALInnerInvariantReflection

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALStageFineSetup
open GeneralMultibrot.ActualALStageRegistry GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.ActualALPhysicalInvariantTransport
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4800000

theorem actual_AL_stage_invariant_splice {d p q:ℕ}(hd:2≤d)(hq:2≤q)(hp:3≤p){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H)
    {X:Set ℂ}(Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))(O:ReturnGeom Lold)(R:ReturnGeom L)
    (hSub:littleFill L⊆littleFill Lold)
    (S₀:CellSystem hd c H Lold X)
    (N:CellSystem hd c H L (X∪range (fun j:Fin p=>(criticalIter d c)^[j.val] y)))
    (St:StageStep hd c H L N.y (⟨p-1,by omega⟩:Fin p))
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:StagePhysicalRegistry St A B){bs bt:ℕ}
    (hBound:∀i,G.num i≤bs)(hNum:∀i,0<G.num i)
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
    (η:ℝ→ℂ)(hη:Continuous η)
    (hη0:η 0∈stagePeriodic L)(hηNo:η 0∉stageFineCusps St)
    (hηout:∀t∈Ioc (0:ℝ) 1,η t∉stageFine St)
    (hRefs:∀x∈F,∃δ:C(I,ℂ),actualIntrinsicPathRep
      (paddedLo (optionMarkNum G.targetNum) (optionMarkList G.targetR))
      (paddedHi (optionMarkNum G.targetNum) (optionMarkList G.targetR)) x δ∧
      δ 0∉stageCoarseCusps St∧δ 1∉stageCoarseCusps St∧
      ∀t∈Ioo (0:I) 1,δ t∉(criticalIter d c) '' (η '' Icc 0 1)):
    ∀x∈F,actualIntrinsicProperAvoiding
      (paddedLo (optionMarkNum G.targetNum) (optionMarkList G.targetR))
      (paddedHi (optionMarkNum G.targetNum) (optionMarkList G.targetR)) x (stageAvoid L H η):=by
  classical
  obtain ⟨V⟩:=@actual_AL_stage_avoidance_geometry d d p q hd hq hp c y hc hy H hH X Lold L O R hSub S₀ N St A B η hη hη0 hηNo hηout
  have hTwo:=@actual_AL_stage_coarse_num_two d d p q hd hq hp c y hc hy H X Lold L O R hSub S₀ N St A B G
  obtain ⟨F',hMem,hF'⟩:=actual_inner_finset_dictionary F (fun x hx=>(hEss x hx).1)
  let lo:=paddedLo (b:=bt) (optionMarkNum G.targetNum) (optionMarkList G.targetR)
  let hi:=paddedHi (b:=bt) (optionMarkNum G.targetNum) (optionMarkList G.targetR)
  let lo':=paddedLo (b:=bs) (optionMarkNum G.num) (optionMarkList G.r)
  let hi':=paddedHi (b:=bs) (optionMarkNum G.num) (optionMarkList G.r)
  have hRef':∀x∈F',∃δ:C(I,ℂ),actualIntrinsicPathRep (paddedLo G.targetNum G.targetR) (paddedHi G.targetNum G.targetR) x δ∧
      δ 0∉stageCoarseCusps St∧δ 1∉stageCoarseCusps St∧
      ∀t∈Ioo (0:I) 1,δ t∉(criticalIter d c) '' (η '' Icc 0 1):=by
    intro x hx
    obtain ⟨δ,hδ,hδ0,hδ1,hδOut⟩:=hRefs (pushInnerClass x) ((hMem x).2 hx)
    exact ⟨δ,(actual_inner_path_rep_iff lo hi x δ).2 hδ,hδ0,hδ1,hδOut⟩
  intro x hx
  obtain ⟨x',hx',hX'⟩:=hF' x hx
  have he:EssentialMarkedPair G.targetNum G.targetR x':=
    (actual_inner_essential_iff (optionMarkNum G.targetNum) (optionMarkList G.targetR) x').2
      (hX'.symm ▸ (hEss x hx).2)
  have hr:=actual_AL_reflect_inner_physical_realization A.S St.fineHoles.openU lo hi lo' hi'
    (hf:=show ContinuousOn (criticalIter d c) {z|greenPotential d c z<H/(d:ℝ)} from by unfold criticalIter;fun_prop)
    F F' hF' (x:=x') (hX'.symm ▸ hReal x hx)
  have hAvoid:=actual_AL_one_oriented_class_avoidance hc.1 V G hBound hNum hTwo F' hRef' he hr
  exact hX' ▸ actual_inner_proper_avoiding_push lo hi x' _ hAvoid

end GeneralMultibrot.ActualALMeasuredSelection
