/-
The exact relative intrinsic phase period follows from the genuine
injective phase semiconjugacy. Exact absolute physical ray period n*q
at a point fixed by the n-th return becomes exact q (not just a divisor)
in the model, with no independent intrinsic portrait assumption.
-/
module
public import GeneralMultibrot.ActualHybridPhaseAdjacency

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.UnbrokenPeriodicProfile
noncomputable section
namespace GeneralMultibrot.ActualHybridExactModelPhasePeriod
set_option maxHeartbeats 1000000

/-- Actual full-phase injection and exact semiconjugacy transfer the
minimum ray period through one old return. -/
theorem exact_model_phase_period_of_injective {d n q:ℕ} (hd:2≤d) (hn:0<n)
    {c b u:ℂ} (hc:c∈multibrotSet d) (hFix:orbitPoint d c b n=b)
    (hu:u∈actualLandedPhases d hd c b) (hPer:u^(d^(n*q))=u)
    (hMin:∀k:ℕ,0<k → u^(d^k)=u → n*q≤k)
    {H:ℂ→ℂ} (hI:InjOn H (actualLandedPhases d hd c b))
    (hEq:∀v∈actualLandedPhases d hd c b,H (v^(d^n))=(H v)^d) :
    (H u)^(d^q)=H u ∧ ∀m:ℕ,0<m→(H u)^(d^m)=H u→q≤m := by
  let S:=actualLandedPhases d hd c b
  let F:ℂ→ℂ:=fun v=>v^(d^n)
  have hMap:MapsTo F S S := by
    intro v hv
    refine ⟨by simp [F,norm_pow,hv.1],?_⟩
    have h:=image_ray_lands hd (globalChart d hd) hc hv.1 n hv.2
    rwa [hFix] at h
  have hIter (m:ℕ):F^[m] u=u^(d^(n*m)) := by
    rw [show F^[m] u=u^((d^n)^m) from iterate_phase_power (d^n) m u,←pow_mul]
  have hSemiconj:∀m:ℕ,H (F^[m] u)=(H u)^(d^m) := by
    intro m
    induction m with
    | zero=>simp
    | succ m ih=>
      rw [Function.iterate_succ_apply']
      change H ((F^[m] u)^(d^n))=(H u)^(d^(m+1))
      rw [hEq _ (hMap.iterate m hu),ih,←pow_mul,pow_succ]
  refine ⟨?_,?_⟩
  · rw [←hSemiconj,hIter,hPer]
  · intro m hm he
    rw [←hSemiconj] at he
    have hh:=hI (hMap.iterate m hu) hu he
    rw [hIter] at hh
    exact (Nat.mul_le_mul_left_iff hn).1 (hMin _ (Nat.mul_pos hn hm) hh)

end GeneralMultibrot.ActualHybridExactModelPhasePeriod
