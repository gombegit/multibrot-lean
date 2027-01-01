/-  Retain a literal selected raw-tail index j+1 (hence its
actual previous successful satellite step) through one physical
tower, the two exact normalized model towers, and the same
anchored AL cell recursion. Width estimates may now be applied
to THESE chosen states; there is no independent model or mark
selection at the end of width induction. -/
module
public import GeneralMultibrot.ActualB13BoundedRawTailALOrigin
public import GeneralMultibrot.ActualB13RetainedPhysicalTailAtRawIndex
public import GeneralMultibrot.ActualB13FixedModelsFromOnePairedPhysicalTailShrunk
public import GeneralMultibrot.ActualALBoundedModelCellTowerExactAnchor
public import GeneralMultibrot.ActualB13OriginalRigidityFromEqualModelAfterRawStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualALBoundedModelCellTower
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5900000

theorem actual_bounded_raw_tail_AL_origin_of_given_physical_tower {d bound:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (s:ℕ→PairState d hd a b)(hs:∀i,ActualSatelliteStep hd (s i) (s (i+1)))
    (j:ℕ)(C:SharedRelativeCharts (s (j+1)).2)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    (T₀:PhysicalTower d hd E a b (s 0).1)
    (hP₀:∀i,towerPeriod (s 0).1 T₀.q i=(s i).1)
    (hFillA₀:∀i,stageZeroSurvivor (T₀.stage i).S a=littleFill (s (i+1)).2.base.left.L)
    (hFillB₀:∀i,stageZeroSurvivor (T₀.stage i).S b=littleFill (s (i+1)).2.base.right.L)
    (hBound:∀i,T₀.q i≤bound):
    Nonempty (ActualBoundedRawTailALOrigin (bound:=bound) (E:=E) s j C):=by
  classical
  obtain ⟨T,hQ,_,_,Ra,Rb,hPeriod,hRa,hRb,hNestA,hNestB,hFa,hFb⟩:=
    actual_raw_tail_retains_given_physical_tower s hs T₀ hP₀ hFillA₀ hFillB₀ (j+1)
  have hTBound(i:ℕ):T.q i≤bound:=by rw[hQ];exact hBound (j+1+i)
  have hA0:littleFill (Ra 0).L=littleFill (s (j+1)).2.base.left.L:=by simpa only[Nat.add_zero] using hRa 0
  have hB0:littleFill (Rb 0).L=littleFill (s (j+1)).2.base.right.L:=by simpa only[Nat.add_zero] using hRb 0
  obtain ⟨Ua,Ub,hPA,hPB,hQA,hQB,hIA,hIB⟩:=
    actual_fixed_models_from_one_paired_physical_tail_shrunk hd (s (j+1)).2.base.hn E hE ha hb T hTBound
      C.Ca C.Cb Ja Jb hJa hJb Ra Rb hA0 hB0 hNestA hNestB hFa hFb
  obtain ⟨Sa,Aa,hBaseA,hNextA,hAnchorA⟩:=actual_bounded_model_cell_tower_exact_anchor Ua hE C.Ca.ha (show (0:ℝ)<1 by norm_num)
  obtain ⟨Sb,Ab,hBaseB,hNextB,hAnchorB⟩:=actual_bounded_model_cell_tower_exact_anchor Ub hE C.Cb.ha (show (0:ℝ)<1 by norm_num)
  exact ⟨⟨T,Ra,Rb,hPeriod,hRa,hRb,hA0,hB0,hNestA,hNestB,hFa,hFb,hTBound,
    Ua,Ub,hPA,hPB,hQA,hQB,hIA,hIB,Sa,Sb,Aa,Ab,hBaseA,hBaseB,hNextA,hNextB,hAnchorA,hAnchorB⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
