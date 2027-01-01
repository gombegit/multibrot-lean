/- Preserve the actual raw successful satellite witnesses
and exact tracked zero fills in the eventual pure-satellite
alternative of the marked mixed census. The old API discarded
both witnesses at the final existential. No case is changed. -/
module
public import GeneralMultibrot.ActualMarkedMixedPhysicalTower
public import GeneralMultibrot.ActualB13PairedRawTowerExactFills
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDensity
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualPrimitiveMixedDeepReturns
open GeneralMultibrot.ActualStrongPairedSatelliteCensus GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_marked_mixed_infinite_marked_primitive_or_exact_raw_physical_tower {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (V:ℕ→MixedState d hd a b)(hNext:∀i:ℕ,MarkedMixedNext (V i) (V (i+1)))
    (hGrowth:∀i:ℕ,2^i≤(V i).1):
    ((∀N:ℕ,∃i≥N,MarkedPhysicalPrimitiveStep (V i) (V (i+1)))∧
      DeepLittleReturns d a∧DeepLittleReturns d b)∨
      ∃N:ℕ,∃T:PhysicalTower d hd E a b (V N).1,
        (∀i,ActualSatelliteStep hd (V (N+i)) (V (N+i+1)))∧
        (∀i,towerPeriod (V N).1 T.q i=(V (N+i)).1)∧
        (∀i,stageZeroSurvivor (T.stage i).S a=littleFill (V (N+i+1)).2.base.left.L)∧
        ∀i,stageZeroSurvivor (T.stage i).S b=littleFill (V (N+i+1)).2.base.right.L:=by
  classical
  by_cases hMany:∀N:ℕ,∃i≥N,MarkedPhysicalPrimitiveStep (V i) (V (i+1))
  · refine Or.inl ⟨hMany,?_⟩
    apply actual_primitive_infinite_mixed_deep_returns hd ha.1 hb.1 V hGrowth
    intro N
    obtain ⟨i,hi,hP⟩:=hMany N
    exact ⟨i,hi,marked_physical_primitive_step_forget hP⟩
  · push_neg at hMany
    obtain ⟨N,hN⟩:=hMany
    let s:ℕ→PairState d hd a b:=fun i=>V (N+i)
    have hStep(i:ℕ):ActualSatelliteStep hd (s i) (s (i+1)):=by
      change ActualSatelliteStep hd (V (N+i)) (V (N+(i+1)))
      rw[show N+(i+1)=N+i+1 by omega]
      exact (hNext (N+i)).2.resolve_left (hN _ (by omega))
    obtain ⟨T,hP,hFill⟩:=actual_paired_physical_tower_exact_raw_fills hd E hE ha hb hCut s hStep
    refine Or.inr ⟨N,T,?_,hP,?_,?_⟩
    · intro i;simpa only[s,Nat.add_assoc] using hStep i
    · intro i
      rw [show N+i+1=N+(i+1) by omega]
      exact (hFill i).1
    · intro i
      rw [show N+i+1=N+(i+1) by omega]
      exact (hFill i).2

end GeneralMultibrot.ActualNormalizedFilledEnd
