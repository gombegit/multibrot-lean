/- Exact retention from the genuine original pure-satellite
recursion at EVERY depth. The selected PhysicalTower has its
two physical critical-zero fills literally equal to the two
raw tracked returns. This is stronger than mere stage copy
membership and is needed for the SAME fixed prefix charts. -/
module
public import GeneralMultibrot.ActualB13PairedRawStageExactFill
public import GeneralMultibrot.ActualCharacteristicGapWidth
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3400000

theorem actual_paired_physical_stage_of_raw_step_exact_fills {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {S T:PairState d hd a b}(hStep:ActualSatelliteStep hd S T):
    ∃q:ℕ,2≤q∧T.1=S.1*q∧
      ∃W:PhysicalStage d hd E a b S.1 q,
        stageZeroSurvivor W.S a=littleFill T.2.base.left.L∧
        stageZeroSurvivor W.S b=littleFill T.2.base.right.L:=by
  rcases S with ⟨p,S⟩
  rcases T with ⟨m,T⟩
  obtain ⟨q,hq,hm,_,_,x,hxK,y,hyK,hx,hy,A,B,hG,hG',hB1,hAP,hAM,_,_,_,_⟩:=hStep
  change m=p*q at hm
  subst m
  obtain ⟨W,hWa,hWb,_⟩:=actual_paired_stage_from_both_tracked_exact_fills hd hq E hE ha hb hCut
    T.base.left T.base.right hx hy hxK hyK hG.1 hG.2.1 hG'.1
    (ActualCharacteristicGapWidth.phaseAngle_ne_of_strict_turn hG.2.2.1 hB1) hAP hAM
  exact ⟨q,hq,rfl,W,hWa,hWb⟩

theorem actual_paired_stage_cast_survivor {d p p' q:ℕ}{hd:2≤d}{E:ExteriorData d}{a b c:ℂ}
    (he:p=p')(W:PhysicalStage d hd E a b p q):
    stageZeroSurvivor ((he ▸ W:PhysicalStage d hd E a b p' q).S) c=stageZeroSurvivor W.S c:=by
  subst p'
  rfl

theorem actual_paired_physical_tower_exact_raw_fills {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (s:ℕ→PairState d hd a b)(hSteps:∀i:ℕ,ActualSatelliteStep hd (s i) (s (i+1))):
    ∃T:PhysicalTower d hd E a b (s 0).1,
      (∀i:ℕ,towerPeriod (s 0).1 T.q i=(s i).1)∧
      ∀i:ℕ,stageZeroSurvivor (T.stage i).S a=littleFill (s (i+1)).2.base.left.L∧
        stageZeroSurvivor (T.stage i).S b=littleFill (s (i+1)).2.base.right.L:=by
  classical
  choose q hq hMul W hWa hWb using fun i:ℕ=>
    actual_paired_physical_stage_of_raw_step_exact_fills hd E hE ha hb hCut (hSteps i)
  have hP:∀i:ℕ,towerPeriod (s 0).1 q i=(s i).1:=by
    intro i
    induction i with
    | zero=>rfl
    | succ i ih=>change towerPeriod (s 0).1 q i*q i=(s (i+1)).1
                 rw[ih]
                 exact (hMul i).symm
  let T:PhysicalTower d hd E a b (s 0).1:=⟨q,fun i=>(hP i).symm ▸ W i⟩
  refine ⟨T,hP,fun i=>⟨?_,?_⟩⟩
  · change stageZeroSurvivor (((hP i).symm ▸ W i:PhysicalStage d hd E a b (towerPeriod (s 0).1 q i) (q i)).S) a=_
    rw[actual_paired_stage_cast_survivor]
    exact hWa i
  · change stageZeroSurvivor (((hP i).symm ▸ W i:PhysicalStage d hd E a b (towerPeriod (s 0).1 q i) (q i)).S) b=_
    rw[actual_paired_stage_cast_survivor]
    exact hWb i

end GeneralMultibrot.ActualNormalizedFilledEnd
