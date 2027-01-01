/-  At a later actual successful raw step keep the EXACT
physical tower suffix already selected by the mixed census.
Its stages and zero fills are only index-transported, never
chosen again. -/
module
public import GeneralMultibrot.ActualB13MixedTailRetainsRawAndFill
public import GeneralMultibrot.ActualALFixedTailModelTower
public import GeneralMultibrot.ActualB13TrackedPhysicalTailOriginFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatelliteCensus GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualGRStageSemicontinuity GeneralMultibrot.ActualALFixedTailModelTower
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5200000

def actual_physical_tower_cast {d N N':ℕ}{hd:2≤d}{E:ExteriorData d}{a b:ℂ}
    (e:N=N')(T:PhysicalTower d hd E a b N):PhysicalTower d hd E a b N':=e ▸ T

theorem actual_physical_tower_cast_q {d N N':ℕ}{hd:2≤d}{E:ExteriorData d}{a b:ℂ}
    (e:N=N')(T:PhysicalTower d hd E a b N):(actual_physical_tower_cast e T).q=T.q:=by cases e;rfl

theorem actual_physical_tower_cast_zero {d N N':ℕ}{hd:2≤d}{E:ExteriorData d}{a b c:ℂ}
    (e:N=N')(T:PhysicalTower d hd E a b N)(i:ℕ):
    stageZeroSurvivor ((actual_physical_tower_cast e T).stage i).S c=stageZeroSurvivor (T.stage i).S c:=by
  cases e;rfl

private theorem stage_survivor_period_cast {d p p' q:ℕ}{hd:2≤d}{E:ExteriorData d}{a b c:ℂ}
    (he:p=p')(S:PhysicalStage d hd E a b p q):
    stageZeroSurvivor ((he ▸ S:PhysicalStage d hd E a b p' q).S) c=stageZeroSurvivor S.S c:=by
  cases he
  rfl

theorem actual_raw_tail_retains_given_physical_tower {d:ℕ}{hd:2≤d}{E:ExteriorData d}
    {a b:ℂ}(s:ℕ→PairState d hd a b)(hs:∀i,ActualSatelliteStep hd (s i) (s (i+1)))
    (T₀:PhysicalTower d hd E a b (s 0).1)
    (hP₀:∀i,towerPeriod (s 0).1 T₀.q i=(s i).1)
    (hFillA₀:∀i,stageZeroSurvivor (T₀.stage i).S a=littleFill (s (i+1)).2.base.left.L)
    (hFillB₀:∀i,stageZeroSurvivor (T₀.stage i).S b=littleFill (s (i+1)).2.base.right.L)
    (j:ℕ):
    ∃T:PhysicalTower d hd E a b (s j).1,
      T.q=(fun i=>T₀.q (j+i))∧
      (∀i,stageZeroSurvivor (T.stage i).S a=stageZeroSurvivor (T₀.stage (j+i)).S a)∧
      (∀i,stageZeroSurvivor (T.stage i).S b=stageZeroSurvivor (T₀.stage (j+i)).S b)∧
      ∃Ra:∀i,TrackedReturn d hd a (towerPeriod (s j).1 T.q i),
      ∃Rb:∀i,TrackedReturn d hd b (towerPeriod (s j).1 T.q i),
        (∀i,towerPeriod (s j).1 T.q i=(s (j+i)).1)∧
        (∀i,littleFill (Ra i).L=littleFill (s (j+i)).2.base.left.L)∧
        (∀i,littleFill (Rb i).L=littleFill (s (j+i)).2.base.right.L)∧
        (∀i,littleFill (Ra (i+1)).L⊆littleFill (Ra i).L)∧
        (∀i,littleFill (Rb (i+1)).L⊆littleFill (Rb i).L)∧
        (∀i,stageZeroSurvivor (T.stage i).S a=littleFill (Ra (i+1)).L)∧
        ∀i,stageZeroSurvivor (T.stage i).S b=littleFill (Rb (i+1)).L:=by
  let T:=actual_physical_tower_cast (hP₀ j) (actualPhysicalTail T₀ j)
  have hQ:T.q=(fun i=>T₀.q (j+i)):=actual_physical_tower_cast_q _ _
  have hF(c:ℂ)(i:ℕ):stageZeroSurvivor (T.stage i).S c=stageZeroSurvivor (T₀.stage (j+i)).S c:=by
    exact (actual_physical_tower_cast_zero (hP₀ j) (actualPhysicalTail T₀ j) i).trans
      (by exact stage_survivor_period_cast (actual_tower_period_shift (s 0).1 T₀.q j i).symm (T₀.stage (j+i)))
  have hP(i:ℕ):towerPeriod (s j).1 T.q i=(s (j+i)).1:=by
    rw[hQ,←hP₀ j,actual_tower_period_shift,hP₀]
  let Ra(i:ℕ):TrackedReturn d hd a (towerPeriod (s j).1 T.q i):=(hP i).symm ▸ (s (j+i)).2.base.left
  let Rb(i:ℕ):TrackedReturn d hd b (towerPeriod (s j).1 T.q i):=(hP i).symm ▸ (s (j+i)).2.base.right
  have hRa(i:ℕ):littleFill (Ra i).L=littleFill (s (j+i)).2.base.left.L:=actual_tracked_return_little_fill_period_cast _ _
  have hRb(i:ℕ):littleFill (Rb i).L=littleFill (s (j+i)).2.base.right.L:=actual_tracked_return_little_fill_period_cast _ _
  refine ⟨T,hQ,hF a,hF b,Ra,Rb,hP,hRa,hRb,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨_,_,_,hSub,_,_⟩:=hs (j+i)
    rw[hRa,hRa,show j+(i+1)=j+i+1 by omega];exact hSub
  · intro i
    obtain ⟨_,_,_,_,hSub,_⟩:=hs (j+i)
    rw[hRb,hRb,show j+(i+1)=j+i+1 by omega];exact hSub
  · intro i;rw[hF,hFillA₀,hRa,show j+(i+1)=j+i+1 by omega]
  · intro i;rw[hF,hFillB₀,hRb,show j+(i+1)=j+i+1 by omega]

end GeneralMultibrot.ActualNormalizedFilledEnd
