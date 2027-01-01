/- Actual full H1 applied to the literal image of the complete
inner invariant model dictionary. Full System exterior chart is
the same marked system chosen during calibration. Every inner
oriented side datum retains both original indices, marked
integer turns, the genuine proper Arc, and unique true old star.
Source recovery awaiting kernel verification. -/
module
public import GeneralMultibrot.ActualALH1BoundedModel
public import GeneralMultibrot.ActualALInnerInvariantPush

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

theorem actual_AL_calibrated_inner_model_H1 {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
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
    (F:Finset (IntrinsicClass (fun j=>B.P (some j)) (fun j=>B.h (some j)) bt))
    (hEss:∀x∈F,EssentialMarkedPair G.targetNum G.targetR x)
    (hReal:∀x∈F,PhysicalALRealizes (P:=fun j=>B.P (some j)) (h:=fun j=>B.h (some j))
      (Q:=fun j=>A.P (some j)) (k:=fun j=>A.h (some j)) (b:=bt) (b':=bs)
      (paddedLo G.targetNum G.targetR) (paddedHi G.targetNum G.targetR)
      (paddedLo G.num G.r) (paddedHi G.num G.r)
      (U:={z|greenPotential d c z<H/(d:ℝ)}) (F:=criticalIter d c)
      (show ContinuousOn (criticalIter d c) _ from by unfold criticalIter;fun_prop)
      (stagePeriodic (Sg (i+1)).P.L) (stageFine St) (stageFineCusps St) x (F:Set _))
    (δ:↥F→C(I,ℂ))
    (hRep:∀k:↥F,actualIntrinsicPathRep (paddedLo G.targetNum G.targetR) (paddedHi G.targetNum G.targetR) k.val (δ k))
    (hδI:∀k,InjOn (δ k) (Ioo (0:I) 1))
    (hδ0:∀k,δ k 0∈stagePeriodic (Sg (i+1)).P.L)(hδ1:∀k,δ k 1∈stagePeriodic (Sg (i+1)).P.L)
    (hδDis:∀k l,Disjoint (δ k '' Ioo (0:I) 1) (δ l '' Ioo (0:I) 1)∨
      δ k '' Ioo (0:I) 1=δ l '' Ioo (0:I) 1):
    ∀D:SideDatum (fun j=>B.P (some j)) (fun j=>B.h (some j)) bt,
      Sum.inl (Quotient.mk _ D)∈F→
      ∃ζ:ProperIdealPath (B.h (some D.arc.e)) 0 (B.h (some D.arc.e)) univ D.arc.J,∃ξ:C(I,ℂ),
        (∀t,greenPotential d c (ξ t)<H)∧
        ξ 0∈actualFlower (Sg (i+1)).P.L D.arc.e∧ξ 1∈actualFlower (Sg (i+1)).P.L D.arc.f∧
        (∀t∈Ioo (0:I) 1,B.P (some D.arc.e) (ζ.path t)=ξ t)∧
        ∃!x:↥(Cg i).X,(∀t∈Ioo (0:I) 1,ξ t∈actualStarDisk (Cg i).cell C x)∧
          (∃j:Fin (C D.arc.e).m,((C D.arc.e).b j:ℂ)=x.1)∧
          (∃j:Fin (C D.arc.f).m,((C D.arc.f).b j:ℂ)=x.1):=by
  let L:=(Sg (i+1)).P.L
  let num:=optionMarkNum G.targetNum
  let r:=optionMarkList G.targetR
  let num':=optionMarkNum G.num
  let r':=optionMarkList G.r
  have hF:ContinuousOn (criticalIter d c) {z|greenPotential d c z<H/(d:ℝ)}:=by unfold criticalIter;fun_prop
  obtain ⟨X,e,γ,he,hXEss,hXReal,hXRep,hXI,hX0,hX1,hXDis⟩:=actual_AL_inner_family_push
    num r (paddedLo num r) (paddedHi num r) (paddedLo num' r') (paddedHi num' r') hF
    (stagePeriodic L) (stageFine St) (stageFineCusps St) F hEss hReal δ hRep hδI hδ0 hδ1 hδDis
  have hH1:=actual_AL_H1_bounded_model T hE hc hH Sg Cg i hp N St A B G hPhase hBound hNum C
    X hXEss hXReal γ hXRep hXI hX0 hX1 hXDis
  intro D hD
  let j:↥F:=⟨Sum.inl (Quotient.mk _ D),hD⟩
  have hEq:(e j).val=Sum.inl (Quotient.mk _ (pushInnerDatum D)):=(he j).1
  obtain ⟨i₀,i₁,h₀,h₁,ζ,ξ,hξ₀,hξ₁,hξ,hStar⟩:=hH1 (e j) (pushInnerDatum D) hEq
  have e₀:D.arc.e=i₀:=Option.some.inj h₀
  have e₁:D.arc.f=i₁:=Option.some.inj h₁
  have hE₀:ξ 0∈actualFlower L D.arc.e:=e₀.symm ▸ hξ₀
  have hE₁:ξ 1∈actualFlower L D.arc.f:=e₁.symm ▸ hξ₁
  have hV(t:I):greenPotential d c (ξ t)<H:=by
    by_cases h:t=0
    · rw [h,greenPotential_zero_of_mem_filled hd (St.oldGlobal D.arc.e hE₀)]
      exact hH
    by_cases h':t=1
    · rw [h',greenPotential_zero_of_mem_filled hd (St.oldGlobal D.arc.f hE₁)]
      exact hH
    have ht:t∈Ioo (0:I) 1:=⟨lt_of_le_of_ne t.2.1 (Ne.symm h),lt_of_le_of_ne t.2.2 h'⟩
    rw [←hξ t ht]
    exact ((B.S.af (some D.arc.e)).maps (ζ.interior t ht)).1
  refine ⟨ζ,ξ,hV,hE₀,hE₁,hξ,?_⟩
  subst i₀;subst i₁;exact hStar

end GeneralMultibrot.ActualALMeasuredSelection
