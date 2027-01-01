/- A diameter-relative lower gap for actual critical and repelling
points of a bounded iterate, with every constant independent of
the parent's diameter and of the absolute iterate period. -/
module
public import GeneralMultibrot.ActualReturnCriticalRepellingGap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_relative_critical_repelling_gap {F:ℂ→ℂ}(hF:Differentiable ℂ F)
    {U K:Set ℂ}(hK:IsBounded K)(hKn:K.Nontrivial)
    (hInv:MapsTo F K K){ε R:ℝ}(he:0<ε)(hR:0<R)
    (hSep:∀z∈K,∀t∈K,∀w∉U,dist z t*ε≤dist z w)
    (hBound:∀z:ℂ,∀s:ℝ,0<s→K⊆closedBall z s→∀w∈U,dist (F w) z≤s*R)
    {q b:ℕ}(hq:0<q)(hqb:q≤b){a x:ℂ}(ha:a∈K)(hx:x∈K)
    (hRep:1<‖deriv (F^[q]) a‖)(hCrit:deriv (F^[q]) x=0):
    let C:=max 1 (16*R/ε)
    let t₀:=ε/(64*C^b)
    min t₀ (t₀^2/R)*Metric.diam K≤dist a x:=by
  intro C t₀
  let s:=Metric.diam K
  have hs:0<s:=Metric.diam_pos hKn hK
  let r:=s*ε/16
  let M:=s*R
  have hr:0<r:=by dsimp [r];positivity
  have hM:0<M:=by dsimp [M];positivity
  have hC:1≤C:=le_max_left _ _
  have hCp:0<C:=zero_lt_one.trans_le hC
  have hCM:M/r≤C:=by
    have heq:M/r=16*R/ε:=by dsimp [M,r];field_simp [hs.ne',he.ne'] <;> ring
    rw [heq];exact le_max_right _ _
  have hBall:∀z∈K,closedBall z (4*r)⊆U:=by
    intro z hz w hw
    by_contra hwu
    have hwD:dist z w≤s*ε/4:=by
      have H:=mem_closedBall.1 hw
      rw [dist_comm] at H
      dsimp [r] at H;linarith
    have ht:∀t∈K,dist z t≤s/4:=by
      intro t ht
      have H:dist z t*ε≤s*ε/4:=(hSep z hz t ht w hwu).trans hwD
      apply (mul_le_mul_iff_of_pos_right he).1
      linarith
    have hD:s≤s/2:=Metric.diam_le_of_forall_dist_le (by positivity)
      (fun u hu v hv=>by
        have H:=dist_triangle u z v
        rw [dist_comm u z] at H
        linarith [ht u hu,ht v hv])
    linarith
  have hAK:K⊆closedBall a s:=fun z hz=>mem_closedBall.2 (Metric.dist_le_diam_of_mem hK hz ha)
  have hL:∀w∈U,dist (F w) a≤M:=hBound a s hs hAK
  have hGap:=actual_critical_repelling_gap hF hr hM hC hCM hBall hL hInv hq ha hx hRep hCrit
  let t:=r/(4*C^q)
  have ht:0<t:=by dsimp [t];positivity
  have ht₀:0<t₀:=by dsimp [t₀];positivity
  have hPow:C^q≤C^b:=pow_le_pow_right₀ hC hqb
  have htB:s*t₀≤t:=by
    have heq:s*t₀=s*ε/(64*C^b):=by dsimp [t₀];ring
    have heq':t=s*ε/(64*C^q):=by dsimp [t,r];ring
    rw [heq,heq']
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hPow (by norm_num))
  have htM:s*(t₀^2/R)≤t^2/M:=by
    have heq:s*(t₀^2/R)=(s*t₀)^2/M:=by dsimp [M];field_simp [hs.ne',hR.ne'] <;>ring
    rw [heq]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) htB 2) hM.le
  have hmin:min t₀ (t₀^2/R)*s≤min t (t^2/M):=by
    apply le_min
    · have hh:min t₀ (t₀^2/R)*s≤s*t₀:=by
        rw [mul_comm];exact mul_le_mul_of_nonneg_left (min_le_left _ _) hs.le
      exact hh.trans htB
    · have hh:min t₀ (t₀^2/R)*s≤s*(t₀^2/R):=by
        rw [mul_comm];exact mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le
      exact hh.trans htM
  exact hmin.trans hGap

end GeneralMultibrot.ActualCircleEnergySeparation
