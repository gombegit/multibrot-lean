/-  Retain a literal selected raw-tail index j+1 (hence its
actual previous successful satellite step) through one physical
tower, the two exact normalized model towers, and the same
anchored AL cell recursion. Width estimates may now be applied
to THESE chosen states; there is no independent model or mark
selection at the end of width induction. -/
module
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

structure ActualBoundedRawTailALOrigin {d bound:ℕ}{hd:2≤d}{E:ExteriorData d}{a b:ℂ}
    (s:ℕ→PairState d hd a b)(j:ℕ)(C:SharedRelativeCharts (s (j+1)).2) where
  T:PhysicalTower d hd E a b (s (j+1)).1
  Ra:∀i,TrackedReturn d hd a (towerPeriod (s (j+1)).1 T.q i)
  Rb:∀i,TrackedReturn d hd b (towerPeriod (s (j+1)).1 T.q i)
  period:∀i,towerPeriod (s (j+1)).1 T.q i=(s (j+1+i)).1
  rawFillA:∀i,littleFill (Ra i).L=littleFill (s (j+1+i)).2.base.left.L
  rawFillB:∀i,littleFill (Rb i).L=littleFill (s (j+1+i)).2.base.right.L
  rootFillA:littleFill (Ra 0).L=littleFill (s (j+1)).2.base.left.L
  rootFillB:littleFill (Rb 0).L=littleFill (s (j+1)).2.base.right.L
  nestA:∀i,littleFill (Ra (i+1)).L⊆littleFill (Ra i).L
  nestB:∀i,littleFill (Rb (i+1)).L⊆littleFill (Rb i).L
  physicalFillA:∀i,stageZeroSurvivor (T.stage i).S a=littleFill (Ra (i+1)).L
  physicalFillB:∀i,stageZeroSurvivor (T.stage i).S b=littleFill (Rb (i+1)).L
  bounded:∀i,T.q i≤bound
  Ua:BoundedTower hd E C.Ca.a bound
  Ub:BoundedTower hd E C.Cb.a bound
  periodA:Ua.period=towerPeriod 1 T.q
  periodB:Ub.period=towerPeriod 1 T.q
  relativeA:Ua.relative=T.q
  relativeB:Ub.relative=T.q
  imageA:∀i,Ua.zero i=C.Ca.J ''stageZeroSurvivor (T.stage i).S a
  imageB:∀i,Ub.zero i=C.Cb.J ''stageZeroSurvivor (T.stage i).S b
  Sa:∀i,ControlledStage Ua i
  Sb:∀i,ControlledStage Ub i
  Aa:∀i,CellStateAt Sa 1 i
  Ab:∀i,CellStateAt Sb 1 i
  baseA:(Aa 0).X={(Aa 0).y}
  baseB:(Ab 0).X={(Ab 0).y}
  nextA:∀i,(Aa (i+1)).X=(Aa i).X∪range (fun v:Fin (towerPeriod 1 Ua.relative (i+1))=>(criticalIter d C.Ca.a)^[v.val] (Aa (i+1)).y)
  nextB:∀i,(Ab (i+1)).X=(Ab i).X∪range (fun v:Fin (towerPeriod 1 Ub.relative (i+1))=>(criticalIter d C.Cb.a)^[v.val] (Ab (i+1)).y)
  anchorA:∀i,(Aa i).cell.y=(Aa i).y
  anchorB:∀i,(Ab i).cell.y=(Ab i).y

theorem actual_bounded_raw_tail_AL_origin {d bound:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (s:ℕ→PairState d hd a b)(hs:∀i,ActualSatelliteStep hd (s i) (s (i+1)))
    (j:ℕ)(C:SharedRelativeCharts (s (j+1)).2)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    (hBound:∀i≥j+1,∃q:ℕ,q≤bound∧(s (i+1)).1=(s i).1*q):
    Nonempty (ActualBoundedRawTailALOrigin (bound:=bound) (E:=E) s j C):=by
  classical
  let v:ℕ→PairState d hd a b:=fun i=>s (j+1+i)
  have hv:∀i,ActualSatelliteStep hd (v i) (v (i+1)):=by
    intro i;simpa only[v,Nat.add_assoc] using hs (j+1+i)
  obtain ⟨T,Ra,Rb,hPeriod,hRa,hRb,hNestA,hNestB,hFa,hFb⟩:=
    actual_tracked_physical_tail_origin_family hd E hE ha hb hCut v hv
  have hTBound(i:ℕ):T.q i≤bound:=by
    obtain ⟨q,hq,hEq⟩:=hBound (j+1+i) (by omega)
    have hEq':(s (j+1+i)).1*T.q i=(s (j+1+i)).1*q:=by
      calc _=towerPeriod (v 0).1 T.q (i+1):=by rw[towerPeriod,hPeriod]
           _=(s (j+1+i+1)).1:=hPeriod (i+1)
           _=_:=hEq
    rw[Nat.eq_of_mul_eq_mul_left (s (j+1+i)).2.base.hn hEq']
    exact hq
  have hA0:littleFill (Ra 0).L=littleFill (s (j+1)).2.base.left.L:=by simpa[v] using hRa 0
  have hB0:littleFill (Rb 0).L=littleFill (s (j+1)).2.base.right.L:=by simpa[v] using hRb 0
  obtain ⟨Ua,Ub,hPA,hPB,hQA,hQB,hIA,hIB⟩:=
    actual_fixed_models_from_one_paired_physical_tail_shrunk hd (s (j+1)).2.base.hn E hE ha hb T hTBound
      C.Ca C.Cb Ja Jb hJa hJb Ra Rb hA0 hB0 hNestA hNestB hFa hFb
  obtain ⟨Sa,Aa,hBaseA,hNextA,hAnchorA⟩:=actual_bounded_model_cell_tower_exact_anchor Ua hE C.Ca.ha (show (0:ℝ)<1 by norm_num)
  obtain ⟨Sb,Ab,hBaseB,hNextB,hAnchorB⟩:=actual_bounded_model_cell_tower_exact_anchor Ub hE C.Cb.ha (show (0:ℝ)<1 by norm_num)
  exact ⟨⟨T,Ra,Rb,hPeriod,hRa,hRb,hA0,hB0,hNestA,hNestB,hFa,hFb,hTBound,
    Ua,Ub,hPA,hPB,hQA,hQB,hIA,hIB,Sa,Sb,Aa,Ab,hBaseA,hBaseB,hNextA,hNextB,hAnchorA,hAnchorB⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
