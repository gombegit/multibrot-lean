/-  One actual pure-satellite tail of raw paired returns gives
the exact tracked-return family indexed by its fixed physical
tower, not an arbitrary independently marked family. -/
module
public import GeneralMultibrot.ActualB13OriginStagesFromActualALSource
public import GeneralMultibrot.ActualB13PairedRawTowerExactFills
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatelliteCensus GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3900000

theorem actual_tracked_physical_tail_origin_family {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (s:ℕ→PairState d hd a b)(hSteps:∀i,ActualSatelliteStep hd (s i) (s (i+1))):
    ∃T:PhysicalTower d hd E a b (s 0).1,
    ∃Ra:∀j,TrackedReturn d hd a (towerPeriod (s 0).1 T.q j),
    ∃Rb:∀j,TrackedReturn d hd b (towerPeriod (s 0).1 T.q j),
      (∀i,towerPeriod (s 0).1 T.q i=(s i).1)∧
      (∀j,littleFill (Ra j).L=littleFill (s j).2.base.left.L)∧
      (∀j,littleFill (Rb j).L=littleFill (s j).2.base.right.L)∧
      (∀j,littleFill (Ra (j+1)).L⊆littleFill (Ra j).L)∧
      (∀j,littleFill (Rb (j+1)).L⊆littleFill (Rb j).L)∧
      (∀j,stageZeroSurvivor (T.stage j).S a=littleFill (Ra (j+1)).L)∧
      (∀j,stageZeroSurvivor (T.stage j).S b=littleFill (Rb (j+1)).L):=by
  obtain ⟨T,hPeriod,hFill⟩:=actual_paired_physical_tower_exact_raw_fills hd E hE ha hb hCut s hSteps
  let Ra(j:ℕ):TrackedReturn d hd a (towerPeriod (s 0).1 T.q j):=(hPeriod j).symm ▸ (s j).2.base.left
  let Rb(j:ℕ):TrackedReturn d hd b (towerPeriod (s 0).1 T.q j):=(hPeriod j).symm ▸ (s j).2.base.right
  have hRa(j:ℕ):littleFill (Ra j).L=littleFill (s j).2.base.left.L:=actual_tracked_return_little_fill_period_cast (hPeriod j).symm _
  have hRb(j:ℕ):littleFill (Rb j).L=littleFill (s j).2.base.right.L:=actual_tracked_return_little_fill_period_cast (hPeriod j).symm _
  refine ⟨T,Ra,Rb,hPeriod,hRa,hRb,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨_,_,_,hSub,_,_⟩:=hSteps j
    rw[hRa,hRa];exact hSub
  · intro j
    obtain ⟨_,_,_,_,hSub,_⟩:=hSteps j
    rw[hRb,hRb];exact hSub
  · intro j;exact (hFill j).1.trans (hRa (j+1)).symm
  · intro j;exact (hFill j).2.trans (hRb (j+1)).symm

end GeneralMultibrot.ActualNormalizedFilledEnd
