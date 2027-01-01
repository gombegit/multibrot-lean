/- Selected earlier native chart is a full original periodic
return. Exact time, phase anchor, full preceding flower and
all three relative dyadic budgets are verified on the same
literal Gp/Gn/Ga stages of the selected profile. -/
module
public import GeneralMultibrot.ActualB13H4SelectedNativeFineEnd
public import GeneralMultibrot.ActualDLFiniteGeometryCohort
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLUniformPhysicalRegistrySize
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_selected_native_earlier_original_time
    {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    (X:ActualRecordPhysicalProfile T M)(j i s:ℕ)
    (r:Fin (towerPeriod 1 T.q (j+i+1))):
    let Gp:=X.G (j+i)
    let n:=towerPeriod 1 T.q (j+i+1)
    let t:=towerPeriod 1 T.q (j+i+2)*s
    let F:=(criticalIter d c)^[t]
    let z:=((criticalIter d c)^[r.val] Gp.y)
    let B:=connectedComponentIn (F⁻¹'actualFlower Gp.R.L r) z
    t=s*T.q (j+i+1)*n∧
      F z∈actualFlower Gp.R.L r∧actualFlower Gp.R.L r⊆B:=by
  dsimp only
  let Gp:=X.G (j+i)
  let n:=towerPeriod 1 T.q (j+i+1)
  let t:=towerPeriod 1 T.q (j+i+2)*s
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let z:=((criticalIter d c)^[r.val] Gp.y)
  have ht:t=s*T.q (j+i+1)*n:=by
    dsimp[t,n]
    rw[show j+i+2=(j+i+1)+1 by omega,towerPeriod]
    ring
  have hPhase:((finRotate n:Fin n→Fin n)^[t]) r=r:=by
    rw[ht]
    exact GeneralMultibrot.ActualPeriodicPhysicalEndTower.actual_full_cycle_iterate_return (finRotate n) (actual_finRotate_full_cycle Gp.per.1)
      (s*T.q (j+i+1)) r
  have hMap:MapsTo F (actualFlower Gp.R.L r) (actualFlower Gp.R.L r):=by
    simpa only[hPhase] using GeneralMultibrot.ActualFineIslandComponentChain.actual_cycle_iterate_maps (finRotate n) (actualFlower Gp.R.L) Gp.maps t r
  exact ⟨ht,hMap (Gp.anchor r),(Gp.conn r).subset_connectedComponentIn (Gp.anchor r) hMap⟩

theorem actual_selected_native_uniform_wave_bounds
    {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    (hb:∀n,T.q n≤b)(j i s:ℕ)(hs:s≤4*T.q (j+i+2)+10):
    let u:=T.q (j+i+1)
    let q:=T.q (j+i+2)
    let r:=T.q (j+i+3)
    d^(s*u)≤degreeMax d b∧((d^(s*u):ℕ):ℝ)≤2^(dyadicMax d b)∧
    d^(2*(u*q))≤degreeMax d b∧((d^(2*(u*q)):ℕ):ℝ)≤2^(dyadicMax d b)∧
    d^(2*(u*q*r))≤degreeMax d b∧((d^(2*(u*q*r)):ℕ):ℝ)≤2^(dyadicMax d b):=by
  dsimp only
  have hb0:0<b:=by have:=hb 0;have:2≤T.q 0:=(T.stage 0).S.q_ge;omega
  obtain ⟨h₁,h₂,h₃⟩:=actual_uniform_relative_time_bound hb0 (hb (j+i+1)) (hb (j+i+2))
      (hb (j+i+3)) hs
  obtain ⟨hD₁,hD⟩:=actual_relative_dyadic_bound (show 0<d by omega) h₁
  obtain ⟨hD₂,_⟩:=actual_relative_dyadic_bound (show 0<d by omega) h₂
  obtain ⟨hD₃,_⟩:=actual_relative_dyadic_bound (show 0<d by omega) h₃
  have hT₂:d^(2*(T.q (j+i+1)*T.q (j+i+2)))≤degreeMax d b:=by
    simpa only[Nat.mul_assoc] using hD₂
  have hT₃:d^(2*(T.q (j+i+1)*T.q (j+i+2)*T.q (j+i+3)))≤degreeMax d b:=by
    simpa only[Nat.mul_assoc] using hD₃
  exact ⟨hD₁,(by exact_mod_cast hD₁ : ((d^(s*T.q (j+i+1)):ℕ):ℝ)≤_).trans hD,
    hT₂,(by exact_mod_cast hT₂ : ((d^(2*(T.q (j+i+1)*T.q (j+i+2))):ℕ):ℝ)≤_).trans hD,
    hT₃,(by exact_mod_cast hT₃ : ((d^(2*(T.q (j+i+1)*T.q (j+i+2)*T.q (j+i+3))):ℕ):ℝ)≤_).trans hD⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
