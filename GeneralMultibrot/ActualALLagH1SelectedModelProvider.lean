/- H1 for the entire literal normalized image of the measured
actual sewn invariant family. The true marked model registry is
the one constructed on the same actual charts. The sole fine
relabel is its proved component/phase bijection; no new
representative or class is inserted. The actual standard cut
cells are chosen once from the same Phase-A state. Recovered
source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALLagH1InvariantModelFamily
public import GeneralMultibrot.ActualALCalibratedInnerModelH1Cast

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.ActualALPhysicalInvariantTransport
noncomputable section
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ActualPhaseAStarPathClassification (actualStarDisk)
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3300000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)
    (W:LagH1ModelRegistry A M R U C₀ C₁ L₀ L₁ Z)
    (hp:3≤towerPeriod 1 T'.relative (i+1))
    {F:Finset (IntrinsicClass M.marked.B.S.P M.marked.B.S.h b)}
    (Y:LagH1InvariantFamily A M R U C₀ C₁ L₀ L₁ Z hp F)

local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "Pmod"=>(fun j=>Z.D₀.model.P (some j))
local notation "hmod"=>(fun j=>Z.D₀.model.h (some j))
local notation "Qmod"=>(fun j=>Z.D₁.model.P (some j))
local notation "kmod"=>(fun j=>Z.D₁.model.h (some j))

include W in
theorem actual_AL_lag_H1_selected_model_provider (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)
    (hb:∀l,T.q l≤b):
    ∃C:∀j:Fin p,CutCell hd A.support.a (M.Z i).X
      (cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample j))
      (actualFlower (M.S (i+1)).P.L j) (lagModelHeight A),
      ∀D:SideDatum Pmod hmod b,Sum.inl (Quotient.mk _ D)∈Y.model→
        ∃ζ:ProperIdealPath (hmod D.arc.e) 0 (hmod D.arc.e) univ D.arc.J,∃ξ:C(I,ℂ),
          (∀t,ξ t∈lagModelDisk A 0)∧
          ξ 0∈actualFlower (M.S (i+1)).P.L D.arc.e∧ξ 1∈actualFlower (M.S (i+1)).P.L D.arc.f∧
          (∀t∈Ioo (0:I) 1,Pmod D.arc.e (ζ.path t)=ξ t)∧
          ∃!x:↥(M.Z i).X,(∀t∈Ioo (0:I) 1,ξ t∈actualStarDisk (M.Z i).cell C x)∧
            (∃j:Fin (C D.arc.e).m,((C D.arc.e).b j:ℂ)=x.1)∧
            (∃j:Fin (C D.arc.f).m,((C D.arc.f).b j:ℂ)=x.1):=by
  have hH:=lagModelHeight_pos A
  have hq:2≤T'.relative (i+1):=(T'.bound (i+1)).1
  obtain ⟨C,_⟩:=actual_state_cut_cells hd hq A.support.ha (M.Z (i+1)).per hH
    (M.S i).P.L (M.S (i+1)).P.L (M.S i).geom (M.S (i+1)).geom (M.Z i).cell M.New M.sub
    (fun _=>∅) (fun _=>finite_empty)
  obtain ⟨hC,hObst,hCusp⟩:=actual_AL_lag_H1_stage_sets A M R U C₀ C₁ L₀ L₁ Z W hc
  have hBound(j:Fin _):W.G.num j≤d*b:=by
    rw [W.num1]
    exact (C₁.bound (W.e j)).trans (by simpa only [pow_one] using Nat.mul_le_mul_left d (T'.bound (i+1)).2)
  have hNum(j:Fin _):0<W.G.num j:=(W.num1 j).symm ▸ C₁.pos (W.e j)
  have hReal:∀x∈Y.model,PhysicalALRealizes (P:=Pmod) (h:=hmod)
      (Q:=fun j=>Qmod (W.e j)) (k:=fun j=>kmod (W.e j)) (b:=b) (b':=d*b)
      (paddedLo C₀.num Z.r₀m) (paddedHi C₀.num Z.r₀m)
      (paddedLo (fun j=>C₁.num (W.e j)) (fun j=>Z.r₁m (W.e j)))
      (paddedHi (fun j=>C₁.num (W.e j)) (fun j=>Z.r₁m (W.e j)))
      (U:={z|greenPotential d A.support.a z<lagModelHeight A/(d:ℝ)})
      (F:=criticalIter d A.support.a) (show ContinuousOn (criticalIter d A.support.a) _ from by unfold criticalIter;fun_prop)
      (stagePeriodic (M.S (i+1)).P.L) (stageFine W.St) (stageFineCusps W.St) x (Y.model:Set _):=by
    intro x hx
    have h:=Y.real x hx
    rw [hC,hObst,hCusp] at h
    have h':= (actual_AL_fine_physical_invariant_reindex W.e _ _ _ _ _ _ _ _ x (Y.model:Set _)).mp h
    simp only [lagModelDisk,pow_one] at h'
    exact h'
  have hEnd0(x:↥Y.model):Y.δ x 0∈stagePeriodic (M.S (i+1)).P.L:=by
    rw [←hC,relativeCoarseUnion,image_iUnion]
    exact Y.ends0 x
  have hEnd1(x:↥Y.model):Y.δ x 1∈stagePeriodic (M.S (i+1)).P.L:=by
    rw [←hC,relativeCoarseUnion,image_iUnion]
    exact Y.ends1 x
  have hH1:=actual_AL_calibrated_inner_model_H1_equal_charts T' hE A.support.ha hH M.S M.Z i hp M.New W.St
    W.F W.B W.G W.phaseMap hBound hNum C
    Pmod hmod (fun j=>Qmod (W.e j)) (fun j=>kmod (W.e j))
    (by funext j;exact (congrFun W.BP (some j)).symm) (by funext j;exact (congrFun W.Bh (some j)).symm)
    (funext (fun j=>(W.FP j).symm)) (funext (fun j=>(W.Fh j).symm))
    C₀.num Z.r₀m (fun j=>C₁.num (W.e j)) (fun j=>Z.r₁m (W.e j))
    W.num0.symm W.r0.symm (funext (fun j=>(W.num1 j).symm)) (funext (fun j=>(W.r1 j).symm))
    Y.model Y.essential hReal Y.δ Y.rep Y.inj hEnd0 hEnd1 Y.disj
  refine ⟨C,?_⟩
  intro D hD
  obtain ⟨ζ,ξ,hξD,h0,h1,hPhys,hStar⟩:=hH1 D hD
  exact ⟨ζ,ξ,fun t=>by simpa [lagModelDisk] using hξD t,h0,h1,hPhys,hStar⟩

end GeneralMultibrot.ActualALMeasuredSelection
