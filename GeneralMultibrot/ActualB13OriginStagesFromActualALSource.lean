/-  Bind literal tracked original raw returns and ONE fixed
physical satellite tower to its actual two fixed-global model
towers and the SAME shifted metric towers. Only period-index
casts are made; original/model fills are never independently
reselected. -/
module
public import GeneralMultibrot.ActualB13ShiftedOriginalStageOrigins
public import GeneralMultibrot.ActualB13ShiftedModelTowerExactAnchor
public import GeneralMultibrot.ActualALFixedGlobalModelTower
public import GeneralMultibrot.ActualB13PairedRawTowerExactFills
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualALBoundedModelCellTower
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualGRArbitraryBaseTower (towerPeriod_factor)
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets (ModelChart)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5800000

def actual_origin_stage_cast {d p p' q q':ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}
    (ep:p=p')(eq:q=q')(S:Stage hd E a p q):Stage hd E a p' q':=by
  cases ep;cases eq;exact S

theorem actual_origin_stage_cast_fill {d p p' q q':ℕ}{hd:2≤d}{E:ExteriorData d}{a c:ℂ}
    (ep:p=p')(eq:q=q')(S:Stage hd E a p q):
    stageZeroSurvivor (actual_origin_stage_cast ep eq S) c=stageZeroSurvivor S c:=by
  cases ep;cases eq;rfl

theorem actual_origin_stage_cast_copy {d p p' q q':ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}
    (ep:p=p')(eq:q=q')(S:Stage hd E a p q):
    (actual_origin_stage_cast ep eq S).copy=S.copy:=by cases ep;cases eq;rfl

theorem actual_shifted_origin_stages_from_actual_AL_source {d N:ℕ}{hd:2≤d}{E:ExteriorData d}
    {a b:ℂ}{A:TrackedReturn d hd a N}{B:TrackedReturn d hd b N}
    {Ca:ModelChart A}{Cb:ModelChart B}{bound:ℕ}{Ba Bb:ℝ}
    (T:PhysicalTower d hd E a b N)
    (Ua:BoundedTower hd E Ca.a bound)(Ub:BoundedTower hd E Cb.a bound)
    (Ta:Tower hd Ca.a bound Ba)(Tb:Tower hd Cb.a bound Bb)
    (hpA:∀j,Ta.p j=towerPeriod 1 T.q (j+1))(hpB:∀j,Tb.p j=towerPeriod 1 T.q (j+1))
    (hqA:∀j,Ta.q j=T.q (j+1))
    (hUaP:Ua.period=towerPeriod 1 T.q)(hUbP:Ub.period=towerPeriod 1 T.q)
    (hUaQ:Ua.relative=T.q)(hUbQ:Ub.relative=T.q)
    (hModelA:∀j,littleFill (Ta.L j)=Ua.zero j)(hModelB:∀j,littleFill (Tb.L j)=Ub.zero j)
    (hImageA:∀j,Ua.zero j=Ca.J ''stageZeroSurvivor (T.stage j).S a)
    (hImageB:∀j,Ub.zero j=Cb.J ''stageZeroSurvivor (T.stage j).S b)
    (Ra:∀j,TrackedReturn d hd a (towerPeriod N T.q j))
    (Rb:∀j,TrackedReturn d hd b (towerPeriod N T.q j))
    (hA0:littleFill (Ra 0).L=littleFill A.L)(hB0:littleFill (Rb 0).L=littleFill B.L)
    (hNestA:∀j,littleFill (Ra (j+1)).L⊆littleFill (Ra j).L)
    (hNestB:∀j,littleFill (Rb (j+1)).L⊆littleFill (Rb j).L)
    (hRa:∀j,stageZeroSurvivor (T.stage j).S a=littleFill (Ra (j+1)).L)
    (hRb:∀j,stageZeroSurvivor (T.stage j).S b=littleFill (Rb (j+1)).L):
    Nonempty (∀j,ActualShiftedOriginStageData (E:=E) A B Ca Cb Ta Tb (fun n=>(hpA n).trans (hpB n).symm) j):=by
  classical
  have hP(j:ℕ):actualOriginP Ta j=towerPeriod 1 T.q j:=by
    cases j <;> simp[actualOriginP,towerPeriod,hpA]
  have hQ(j:ℕ):actualOriginQ Ta j=T.q j:=by
    cases j <;> simp[actualOriginQ,towerPeriod,hpA,hqA]
  have hA(j:ℕ):littleFill (Ra j).L⊆littleFill A.L:=by
    induction j with
    | zero=>rw[hA0]
    | succ j ih=>exact (hNestA j).trans ih
  have hB(j:ℕ):littleFill (Rb j).L⊆littleFill B.L:=by
    induction j with
    | zero=>rw[hB0]
    | succ j ih=>exact (hNestB j).trans ih
  refine ⟨fun j=>?_⟩
  let p:=actualOriginP Ta j
  let q:=actualOriginQ Ta j
  have eOld:towerPeriod N T.q j=N*p:=by rw[←towerPeriod_factor,←hP]
  have eNew:towerPeriod N T.q (j+1)=N*(p*q):=by rw[towerPeriod,eOld,←hQ j,Nat.mul_assoc]
  let OA:TrackedReturn d hd a (N*p):=eOld ▸ Ra j
  let OB:TrackedReturn d hd b (N*p):=eOld ▸ Rb j
  let NA:TrackedReturn d hd a (N*(p*q)):=eNew ▸ Ra (j+1)
  let NB:TrackedReturn d hd b (N*(p*q)):=eNew ▸ Rb (j+1)
  have fOA:littleFill OA.L=littleFill (Ra j).L:=actual_tracked_return_little_fill_period_cast eOld (Ra j)
  have fOB:littleFill OB.L=littleFill (Rb j).L:=actual_tracked_return_little_fill_period_cast eOld (Rb j)
  have fNA:littleFill NA.L=littleFill (Ra (j+1)).L:=actual_tracked_return_little_fill_period_cast eNew (Ra (j+1))
  have fNB:littleFill NB.L=littleFill (Rb (j+1)).L:=actual_tracked_return_little_fill_period_cast eNew (Rb (j+1))
  let phys:=actual_origin_stage_cast eOld (hQ j).symm (T.stage j).S
  have fPhysA:stageZeroSurvivor phys a=stageZeroSurvivor (T.stage j).S a:=actual_origin_stage_cast_fill _ _ _
  have fPhysB:stageZeroSurvivor phys b=stageZeroSurvivor (T.stage j).S b:=actual_origin_stage_cast_fill _ _ _
  let Sa:=actual_origin_stage_cast ((congrFun hUaP j).trans (hP j).symm) ((congrFun hUaQ j).trans (hQ j).symm) (Ua.S j)
  let Sb:=actual_origin_stage_cast ((congrFun hUbP j).trans (hP j).symm) ((congrFun hUbQ j).trans (hQ j).symm) (Ub.S j)
  have fSa:stageZeroSurvivor Sa Ca.a=Ua.zero j:=actual_origin_stage_cast_fill _ _ _
  have fSb:stageZeroSurvivor Sb Cb.a=Ub.zero j:=actual_origin_stage_cast_fill _ _ _
  exact {
    oldA:=OA,oldB:=OB,newA:=NA,newB:=NB,
    oldSubA:=by rw[fOA];exact hA j,
    oldSubB:=by rw[fOB];exact hB j,
    newSubA:=by rw[fNA,fOA];exact hNestA j,
    newSubB:=by rw[fNB,fOB];exact hNestB j,
    phys:=phys,physB:=by dsimp [phys]; rw[actual_origin_stage_cast_copy];exact (T.stage j).bCopy,
    physFillA:=by rw[fPhysA,fNA,hRa],
    physFillB:=by rw[fPhysB,fNB,hRb],
    modelA:=Sa,modelB:=Sb,
    modelFillA:=fSa.trans (hModelA j).symm,
    modelFillB:=fSb.trans (hModelB j).symm,
    mapFillA:=by rw[fNA,←hRa];exact (hImageA j).symm.trans (hModelA j).symm,
    mapFillB:=by rw[fNB,←hRb];exact (hImageB j).symm.trans (hModelB j).symm,
    qge:=by rw[hQ];exact (T.stage j).S.q_ge}

end GeneralMultibrot.ActualNormalizedFilledEnd
