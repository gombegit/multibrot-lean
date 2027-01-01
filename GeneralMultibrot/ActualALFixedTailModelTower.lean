/- Reindex the actual physical satellite tower at the SAME retained
prefix return and normalize every descendant through the SAME
global QC chart. This is not a new choice of a synthetic model. -/
module
public import GeneralMultibrot.ActualALFixedGlobalModelTower
public import GeneralMultibrot.ActualGRArbitraryPrefixGeometry
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualALFixedGlobalModelTower
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualALFixedTailModelTower
set_option maxHeartbeats 2100000

theorem actual_tower_period_shift (base:ℕ)(q:ℕ→ℕ)(j i:ℕ):
    towerPeriod (towerPeriod base q j) (fun m=>q (j+m)) i=towerPeriod base q (j+i):=by
  induction i with
  | zero=>simp[towerPeriod]
  | succ i ih=>
    rw[towerPeriod,ih,show j+(i+1)=j+i+1 by omega,towerPeriod]

def actualPhysicalTail {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e base)(j:ℕ):PhysicalTower d hd E c e (towerPeriod base T.q j):=
    ⟨fun i=>T.q (j+i),fun i=>(actual_tower_period_shift base T.q j i).symm ▸ T.stage (j+i)⟩

theorem actual_physical_stage_cast_zero {d p p' q:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (he:p=p')(S:PhysicalStage d hd E c e p q):
    stageZeroSurvivor ((he ▸ S:PhysicalStage d hd E c e p' q).S) c=stageZeroSurvivor S.S c:=by
  cases he;rfl

theorem actual_physical_tail_zero_eq {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e base)(j i:ℕ):
    stageZeroSurvivor ((actualPhysicalTail T j).stage i).S c=stageZeroSurvivor (T.stage (j+i)).S c:=by
  exact actual_physical_stage_cast_zero (actual_tower_period_shift base T.q j i).symm (T.stage (j+i))

theorem actual_AL_fixed_tail_model {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e base)(hE:∀c,E.chart c=parameterPhi d hd c)
    (hc:c∈RepellingInfinite d){b:ℕ}(hB:∀i,T.q i≤b)(j:ℕ)
    (P:MarkedReturnData d (towerPeriod base T.q j) c)(hp:0<towerPeriod base T.q j)
    (hInit:stageZeroSurvivor (T.stage j).S c⊆littleFill P.L)
    {a:ℂ}(ha:a∈RepellingInfinite d)(J:ℂ≃ₜℂ)(hJ0:J 0=0)
    (hConj:∀z∈P.L.U,J ((criticalIter d c)^[towerPeriod base T.q j] z)=criticalIter d a (J z))
    (hImg:J '' littleFill P.L=filledJuliaSet d a):
    ∃T':BoundedTower hd E a b,T'.relative=(fun i=>T.q (j+i))∧
      T'.period=towerPeriod 1 (fun i=>T.q (j+i))∧
      ∀i,T'.zero i=J '' stageZeroSurvivor (T.stage (j+i)).S c:=by
  let S:=actualPhysicalTail T j
  have hS0:stageZeroSurvivor (S.stage 0).S c⊆littleFill P.L:=by
    rw[show stageZeroSurvivor (S.stage 0).S c=stageZeroSurvivor (T.stage (j+0)).S c from actual_physical_tail_zero_eq T j 0]
    simpa using hInit
  obtain ⟨T',hQ,hP,hK⟩:=actual_AL_fixed_global_model_tower hd hp E hE hc S
    (fun i=>hB (j+i)) P hS0 ha J hJ0 hConj hImg
  refine ⟨T',hQ,hP,fun i=>?_⟩
  rw[hK i,show stageZeroSurvivor (S.stage i).S c=stageZeroSurvivor (T.stage (j+i)).S c from actual_physical_tail_zero_eq T j i]


theorem actual_physical_tail_flower_eq {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e base)(j k i:ℕ):
    sourceFlower (actualPhysicalTail T j) k i=sourceFlower T (j+k) i:=by
  unfold sourceFlower
  have hQ:(actualPhysicalTail T j).q=(fun m=>T.q (j+m)):=rfl
  have hZ:sourceZero (actualPhysicalTail T j) k=sourceZero T (j+k):=actual_physical_tail_zero_eq T j k
  rw[hQ,actual_tower_period_shift base T.q j k,hZ]

theorem actual_AL_fixed_tail_flower_image {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e base)(hE:∀c,E.chart c=parameterPhi d hd c)
    {b:ℕ}(j:ℕ)(P:MarkedReturnData d (towerPeriod base T.q j) c)
    (hInit:sourceZero T j⊆littleFill P.L)
    {a:ℂ}(J:ℂ≃ₜℂ)
    (hConj:∀z∈P.L.U,J ((criticalIter d c)^[towerPeriod base T.q j] z)=criticalIter d a (J z))
    (T':BoundedTower hd E a b)(hQ:T'.relative=(fun i=>T.q (j+i)))
    (hP:T'.period=towerPeriod 1 (fun i=>T.q (j+i)))
    (hK:∀i,T'.zero i=J '' sourceZero T (j+i))(k i:ℕ):
    J '' sourceFlower T (j+k) (towerPeriod base T.q j*i)=T'.flower k i:=by
  let S:=actualPhysicalTail T j
  have hS0:sourceZero S 0⊆littleFill P.L:=by
    change stageZeroSurvivor (S.stage 0).S c⊆_
    rw[show stageZeroSurvivor (S.stage 0).S c=stageZeroSurvivor (T.stage (j+0)).S c from actual_physical_tail_zero_eq T j 0]
    simpa only[Nat.add_zero,sourceZero] using hInit
  have hKS:∀i,T'.zero i=J '' sourceZero S i:=by
    intro i;rw[show sourceZero S i=sourceZero T (j+i) from actual_physical_tail_zero_eq T j i];exact hK i
  rw[←actual_physical_tail_flower_eq T j k (towerPeriod base T.q j*i)]
  exact sourceFlower_exact_model_image hE S P hS0 J hConj T' hQ hP hKS k i

end GeneralMultibrot.ActualALFixedTailModelTower
