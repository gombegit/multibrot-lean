/-  Recover both actual characteristic anchors directly from
the already fixed physical stage and exact tracked zero fills.
No auxiliary model-ray or anchor hypothesis is needed. -/
module
public import GeneralMultibrot.ActualB13PairedRawTowerExactFills
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRawPhaseCapture
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_stage_anchors_from_exact_physical_fills {d p q:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(hb:b∈RepellingInfinite d)
    (S:Stage hd E a p q)(hCopy:b∈S.copy)
    (La:LittleReturn d a (p*q))(Lb:LittleReturn d b (p*q))
    (hFa:stageZeroSurvivor S a=littleFill La)(hFb:stageZeroSurvivor S b=littleFill Lb):
    S.x∈criticalIter d a ''littleFill La∧
      ∃y:ℂ,ExactPeriodicPoint d b y p∧y∈criticalIter d b ''littleFill Lb∧
        S.A∈landingAngles d hd b y∧S.B∈landingAngles d hd b y:=by
  obtain ⟨x,hx,hxR,hxA,hxB,_,L,hU,hVc,hVb,hVf,hSkip,h0,hxK,_,_,_,hFill,_,_⟩:=
    S.phase hE S.aInCopy S.a_ne_root
  have hX:x=S.x:=tendsto_nhds_unique hxA S.aLeft
  have hK:stageZeroSurvivor S a=littleFill L:=by
    unfold stageZeroSurvivor stageValueSurvivor
    rw[←hFill]
    exact actual_first_phase_fill_full_preimage hd S.pos L hU h0
  have hbRoot:b≠S.r:=actual_stage_root_excluded_repelling_infinite S hb
  obtain ⟨y,hy,hyR,hyA,hyB,_,K,hKU,hKVc,hKVb,hKVf,hKSkip,hK0,hyK,_,_,_,hFillB,_,_⟩:=
    S.phase hE hCopy hbRoot
  have hK':stageZeroSurvivor S b=littleFill K:=by
    unfold stageZeroSurvivor stageValueSurvivor
    rw[←hFillB]
    exact actual_first_phase_fill_full_preimage hd S.pos K hKU hK0
  refine ⟨?_,y,hy,?_,hyA,hyB⟩
  · rw[←hFa,hK,←hX];exact hxK
  · rw[←hFb,hK'];exact hyK

end GeneralMultibrot.ActualNormalizedFilledEnd
