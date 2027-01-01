/- Cast the actual calibrated model registry only along the
proved literal chart, height and real mark list equalities.
The source family and all oriented proper Arc data are unaltered.
Source recovery awaiting fresh check. -/
module
public import GeneralMultibrot.ActualALCalibratedInnerModelH1

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseAStarDiskSetup GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.ActualALStageFineSetup GeneralMultibrot.ActualALStageRegistry
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.ActualALPhysicalInvariantTransport
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ActualPhaseAStarPathClassification (actualStarDisk)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4700000

theorem actual_AL_calibrated_inner_model_H1_equal_charts {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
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
    (C:∀j:Fin (towerPeriod 1 T.relative (i+1)),CutCell hd c (Cg i).X (cell d hd c (Cg i).X H ((Cg i).cell.sample j)) (actualFlower (Sg (i+1)).P.L j) H)
    (Pm:Fin (towerPeriod 1 T.relative (i+1))→ℂ→ℂ)(hm:Fin (towerPeriod 1 T.relative (i+1))→ℝ)(Qm:Fin (1+d*(towerPeriod 1 T.relative (i+1)-1))→ℂ→ℂ)(km:Fin (1+d*(towerPeriod 1 T.relative (i+1)-1))→ℝ)
    (hPm:Pm=(fun j=>B.P (some j)))(hhm:hm=(fun j=>B.h (some j)))
    (hQm:Qm=(fun j=>A.P (some j)))(hkm:km=(fun j=>A.h (some j)))
    (n₀:Fin (towerPeriod 1 T.relative (i+1))→ℕ)(r₀:Fin (towerPeriod 1 T.relative (i+1))→ℕ→ℝ)(n₁:Fin (1+d*(towerPeriod 1 T.relative (i+1)-1))→ℕ)(r₁:Fin (1+d*(towerPeriod 1 T.relative (i+1)-1))→ℕ→ℝ)
    (hn₀:n₀=G.targetNum)(hr₀:r₀=G.targetR)(hn₁:n₁=G.num)(hr₁:r₁=G.r)
    (F:Finset (IntrinsicClass Pm hm bt))
    (hEss:∀x∈F,EssentialMarkedPair n₀ r₀ x)
    (hReal:∀x∈F,PhysicalALRealizes (P:=Pm) (h:=hm)
      (Q:=Qm) (k:=km) (b:=bt) (b':=bs)
      (paddedLo n₀ r₀) (paddedHi n₀ r₀)
      (paddedLo n₁ r₁) (paddedHi n₁ r₁)
      (U:={z|greenPotential d c z<H/(d:ℝ)}) (F:=criticalIter d c)
      (show ContinuousOn (criticalIter d c) _ from by unfold criticalIter;fun_prop)
      (stagePeriodic (Sg (i+1)).P.L) (stageFine St) (stageFineCusps St) x (F:Set _))
    (δ:↥F→C(I,ℂ))
    (hRep:∀k:↥F,actualIntrinsicPathRep (paddedLo n₀ r₀) (paddedHi n₀ r₀) k.val (δ k))
    (hδI:∀k,InjOn (δ k) (Ioo (0:I) 1))
    (hδ0:∀k,δ k 0∈stagePeriodic (Sg (i+1)).P.L)(hδ1:∀k,δ k 1∈stagePeriodic (Sg (i+1)).P.L)
    (hδDis:∀k l,Disjoint (δ k '' Ioo (0:I) 1) (δ l '' Ioo (0:I) 1)∨
      δ k '' Ioo (0:I) 1=δ l '' Ioo (0:I) 1):
    ∀D:SideDatum Pm hm bt,
      Sum.inl (Quotient.mk _ D)∈F→
      ∃ζ:ProperIdealPath (hm D.arc.e) 0 (hm D.arc.e) univ D.arc.J,∃ξ:C(I,ℂ),
        (∀t,greenPotential d c (ξ t)<H)∧
        ξ 0∈actualFlower (Sg (i+1)).P.L D.arc.e∧ξ 1∈actualFlower (Sg (i+1)).P.L D.arc.f∧
        (∀t∈Ioo (0:I) 1,Pm D.arc.e (ζ.path t)=ξ t)∧
        ∃!x:↥(Cg i).X,(∀t∈Ioo (0:I) 1,ξ t∈actualStarDisk (Cg i).cell C x)∧
          (∃j:Fin (C D.arc.e).m,((C D.arc.e).b j:ℂ)=x.1)∧
          (∃j:Fin (C D.arc.f).m,((C D.arc.f).b j:ℂ)=x.1) :=by
  subst Pm;subst hm;subst Qm;subst km
  subst n₀;subst r₀;subst n₁;subst r₁
  exact actual_AL_calibrated_inner_model_H1 T hE hc hH Sg Cg i hp N St A B G hPhase hBound hNum C F hEss hReal δ hRep hδI hδ0 hδ1 hδDis

end GeneralMultibrot.ActualALMeasuredSelection
