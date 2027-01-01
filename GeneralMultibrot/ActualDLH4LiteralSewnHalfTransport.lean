/- Actual source/target/inclusion relations for physical matched
beta half paths inside the two chosen embedded lag disks. Both
projections are literal local embedded H charts and the positive
return maps between the exact chosen embedded disks. Projection
equality is upgraded to equality of sewn points by target disk
injectivity only there. -/
module
public import GeneralMultibrot.ActualALLagH1InverseStarComponent
public import GeneralMultibrot.ActualALLagMarkedTransport
@[expose] public section
open Set Function Topology Complex unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection

variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N:ℕ}(A:PhysicalLagContext G V A₀ N)

theorem actual_H4_literal_sewn_half_transport (t:ℕ)
    (L₀:LagEmbeddedDisk A 0)(Lt:LagEmbeddedDisk A t)
    (Ret:MarkedReturn (A.time.A t) (A.time.A 0)
      ((criticalIter d c)^[towerPeriod base T.q (j+1)*t]) (d^t))
    {x y:ℂ}(hRx:x∈(A.time.A t).V)(hTy:y∈(A.time.A 0).V)
    (hx:(A.time.A t).H x∈Lt.O A)(hy:(A.time.A 0).H y∈L₀.O A)
    (hRet:((criticalIter d c)^[towerPeriod base T.q (j+1)*t]) x=y):
    Ret.G ((A.time.A t).H x)=(A.time.A 0).H y:=by
  obtain ⟨_,hMaps⟩:=actual_AL_lag_embedded_return_exact_at A (k:=0) (s:=t) (l:=t)
    (Nat.zero_add t).symm Lt L₀ Ret
  apply L₀.bij.injOn (hMaps hx) hy
  have h₁:=(A.time.A t).QH hRx
  have h₂:=(A.time.A 0).QH hTy
  simp only [Function.comp_apply, id_eq] at h₁ h₂
  rw [Ret.rel _ (Lt.subO A hx),h₁,h₂,hRet]

end GeneralMultibrot.ActualALMeasuredSelection
