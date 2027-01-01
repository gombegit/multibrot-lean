/- Actual selected bounded model H1 specialization. Recover the
central-petal divider from its already chosen coherent CellSystem,
use its genuine hybrid child return, and retain exactly the caller
selected stage/marked registry and invariant physical family.
Source recovery pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALH1RetargetedCell
public import GeneralMultibrot.ActualALBoundedModelCellTower
public import GeneralMultibrot.ActualGRForwardNestedReturn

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
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualGRForwardNestedReturn GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
noncomputable section
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ActualPhaseAStarPathClassification (actualStarDisk)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 7800000

theorem actual_AL_H1_bounded_model {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)
    {H:ℝ}(hH:0<H)(Sg:∀i,ControlledStage T i)(Cg:∀i,CellStateAt Sg H i)
    (i:ℕ)(hp:3≤towerPeriod 1 T.relative (i+1))
    (N:CellSystem hd c H (Sg (i+1)).P.L
      ((Cg i).X∪range (fun j:Fin (towerPeriod 1 T.relative (i+1))=>(criticalIter d c)^[j.val] (Cg (i+1)).y)))
    (St:StageStep hd c H (Sg (i+1)).P.L N.y (⟨towerPeriod 1 T.relative (i+1)-1,by omega⟩:Fin (towerPeriod 1 T.relative (i+1))))
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower (Sg (i+1)).P.L))
    (G:StagePhysicalRegistry St A B)(hPhase:G.phaseMap=finePhase St){bs bt:ℕ}
    (hBound:∀i,G.num i≤bs)(hNum:∀i,0<G.num i)
    (C:∀j:Fin (towerPeriod 1 T.relative (i+1)),CutCell hd c (Cg i).X (cell d hd c (Cg i).X H ((Cg i).cell.sample j)) (actualFlower ((Sg (i+1)).P.L) j) H)
    (F:Finset (IntrinsicClass B.P B.h bt))
    (hEss:∀x∈F,InnerEssentialClass (optionMarkNum G.targetNum) (optionMarkList G.targetR) x)
    (hReal:∀x∈F,PhysicalALRealizes (P:=B.P) (h:=B.h) (Q:=A.P) (k:=A.h) (b:=bt) (b':=bs)
      (paddedLo (optionMarkNum G.targetNum) (optionMarkList G.targetR))
      (paddedHi (optionMarkNum G.targetNum) (optionMarkList G.targetR))
      (paddedLo (optionMarkNum G.num) (optionMarkList G.r))
      (paddedHi (optionMarkNum G.num) (optionMarkList G.r))
      (U:={z|greenPotential d c z<H/(d:ℝ)}) (F:=criticalIter d c)
      (show ContinuousOn (criticalIter d c) _ from by unfold criticalIter;fun_prop)
      (stagePeriodic ((Sg (i+1)).P.L)) (stageFine St) (stageFineCusps St) x (F:Set _))
    (δ:↥F→C(I,ℂ))
    (hRep:∀k:↥F,actualIntrinsicPathRep (paddedLo (optionMarkNum G.targetNum) (optionMarkList G.targetR))
      (paddedHi (optionMarkNum G.targetNum) (optionMarkList G.targetR)) k.val (δ k))
    (hδI:∀k,InjOn (δ k) (Ioo (0:I) 1))
    (hδ0:∀k,δ k 0∈stagePeriodic ((Sg (i+1)).P.L))(hδ1:∀k,δ k 1∈stagePeriodic ((Sg (i+1)).P.L))
    (hδDis:∀k l,Disjoint (δ k '' Ioo (0:I) 1) (δ l '' Ioo (0:I) 1)∨
      δ k '' Ioo (0:I) 1=δ l '' Ioo (0:I) 1):
    ∀k:↥F,∀D:SideDatum B.P B.h bt,k.val=Sum.inl (Quotient.mk (actualSideSetoid B.P B.h bt) D)→
      ∃i₀ i₁:Fin (towerPeriod 1 T.relative (i+1)),D.arc.e=some i₀∧D.arc.f=some i₁∧
      ∃ζ:ProperIdealPath (B.h D.arc.e) 0 (B.h D.arc.e) univ D.arc.J,∃ξ:C(I,ℂ),
        ξ 0∈actualFlower ((Sg (i+1)).P.L) i₀∧ξ 1∈actualFlower ((Sg (i+1)).P.L) i₁∧
        (∀t∈Ioo (0:I) 1,B.P D.arc.e (ζ.path t)=ξ t)∧
        ∃!x:↥(Cg i).X,(∀t∈Ioo (0:I) 1,ξ t∈actualStarDisk (Cg i).cell C x)∧
          (∃j:Fin (C i₀).m,((C i₀).b j:ℂ)=x.1)∧(∃j:Fin (C i₁).m,((C i₁).b j:ℂ)=x.1) :=by
  let p:=towerPeriod 1 T.relative (i+1)
  let q:=T.relative (i+1)
  let old:=Sg i
  let child:=Sg (i+1)
  have hq:2≤q:=(T.bound (i+1)).1
  have hSub:littleFill child.P.L⊆littleFill old.P.L:=by
    rw [child.fill,old.fill]
    exact T.zero_nested hE (Nat.le_succ i)
  obtain ⟨Lmod,hModel⟩:=actual_forward_nested_little_return hd (by omega:0<p) (by omega:0<q) old.P child.P hSub
    old.J old.hybrid.zero old.hybrid.conj
  obtain ⟨y,hyK,hy,hRange,u,v,hu,hv,hNe,huP,huM⟩:=actual_AL_zero_divider_from_cell hd hq hc
    (Cg (i+1)).per old.P.L child.P.L (Cg i).cell N
  have hNew:(Cg i).X∪range (fun j:Fin p=>(criticalIter d c)^[j.val] (Cg (i+1)).y)=
      (Cg i).X∪range (fun j:Fin p=>(criticalIter d c)^[j.val] y):=by rw [hRange]
  exact actual_AL_H1_from_retargeted_cell hd hq hp hc hy hH old.P.L child.P.L Lmod.L
    old.geom child.geom hSub (Cg i).cell N hNew hyK old.hybrid hModel.symm hu hv hNe huP huM
    St A B G hPhase hBound hNum C F hEss hReal δ hRep hδI hδ0 hδ1 hδDis

end GeneralMultibrot.ActualALMeasuredSelection
