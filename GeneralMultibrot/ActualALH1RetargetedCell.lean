/- Change only the literal set-index of an already chosen genuine
CellSystem. Its physical marks, calibrated registry, and arbitrary
actual side data remain the same. Recovered source pending check. -/
module
public import GeneralMultibrot.ActualALStageZeroDividerFromCell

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
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 7800000

theorem actual_AL_H1_from_retargeted_cell {d p q:ℕ}(hd:2≤d)(hq:2≤q)(hp:3≤p)
    {c a y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    {H:ℝ}(hH:0<H){X Xnew:Set ℂ}
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))(Lc:LittleReturn d a q)
    (O:ReturnGeom Lold)(R:ReturnGeom L)(hSub:littleFill L⊆littleFill Lold)
    (S₀:CellSystem hd c H Lold X)
    (N:CellSystem hd c H L Xnew)
    (hXnew:Xnew=X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y))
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
          (∃j:Fin (C i₀).m,((C i₀).b j:ℂ)=x.1)∧(∃j:Fin (C i₁).m,((C i₁).b j:ℂ)=x.1) :=by
  subst Xnew
  exact actual_AL_H1_from_intrinsic_family hd hq hp hc hy hH Lold L Lc O R hSub S₀ N hyK T hChildImg
    hu hv hNe huP huM St A B G hPhase hBound hNum C F hEss hReal δ hRep hδI hδ0 hδ1 hδDis

end GeneralMultibrot.ActualALMeasuredSelection
