/- Physical buffered contraction at actual moving scale, with all
exponent-budget conditions absorbed uniformly into Bδ^CE. -/
module
public import GeneralMultibrot.UnboundedMovingContraction
public import GeneralMultibrot.UnboundedMovingScalePhysicalStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedMovingPhysicalContraction
open UnboundedMovingContraction UnboundedMovingActualConf
open UnboundedMovingActualMoved UnboundedMovingScalePhysicalStep
open UnboundedMovingStepData UnboundedMotionLiftCompare
set_option maxHeartbeats 2000000

/-- Explicit uniform exponent budget for all five source contraction
conditions. The small loss x=c₈δ² is retained exactly. -/
theorem actual_buffered_contraction_budget {c₆ C₆ c₈:ℝ}(hc₆:0<c₆)(hC₆:0<C₆)(hc₈:0<c₈)(m:ℕ):
    ∃ CE:ℕ,1≤CE∧∀ Bδ δ A₀ L k a:ℝ,2≤Bδ→0<δ→1/δ≤Bδ→1≤A₀→1≤L→A₀*L≤Bδ^m→
      Bδ^CE≤k→Bδ^CE≤a→
      A₀≤a∧32*A₀≤k∧A₀*L≤c₆*k∧C₆*(A₀*L)≤a∧2*C₆*(A₀^2*L)≤a*(c₈*δ^2):=by
  let C:=max (1/c₆) (max C₆ (max (2*C₆/c₈) 32))
  obtain ⟨N,hN⟩:=((tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)).eventually_ge_atTop C).exists
  let CE:=N+2*m+2
  refine ⟨CE,by dsimp [CE];omega,?_⟩
  intro Bδ δ A₀ L k a hB hδ hδB hA hL hAL hk ha
  have hB1:1≤Bδ:=by linarith
  have hB0:0≤Bδ:=by linarith
  have hA0:0≤A₀:=by linarith
  have hL0:0≤L:=by linarith
  have hC: C≤Bδ^N:=hN.trans (pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)) hB _)
  have hC1:1/c₆≤Bδ^N:=(le_max_left _ _).trans hC
  have hC2:C₆≤Bδ^N:=(le_max_left _ _).trans ((le_max_right _ _).trans hC)
  have hC3:2*C₆/c₈≤Bδ^N:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hC))
  have hC4:32≤Bδ^N:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hC))
  have hMCE:m≤CE:=by dsimp [CE];omega
  have hNMCE:N+m≤CE:=by dsimp [CE];omega
  have hA' : A₀≤Bδ^m:=(le_mul_of_one_le_right hA0 hL).trans hAL
  have hAa:A₀≤a:=(hA'.trans (pow_le_pow_right₀ hB1 hMCE)).trans ha
  have h32:32*A₀≤k:=by
    calc 32*A₀≤Bδ^N*Bδ^m:=mul_le_mul hC4 hA' hA0 (by positivity)
      _=Bδ^(N+m):=by rw [pow_add]
      _≤Bδ^CE:=pow_le_pow_right₀ hB1 hNMCE
      _≤k:=hk
  have h6:A₀*L≤c₆*k:=by
    have h:(1/c₆)*(A₀*L)≤k:=calc
      (1/c₆)*(A₀*L)≤Bδ^N*Bδ^m:=mul_le_mul hC1 hAL (mul_nonneg hA0 hL0) (by positivity)
      _=Bδ^(N+m):=by rw [pow_add]
      _≤Bδ^CE:=pow_le_pow_right₀ hB1 hNMCE
      _≤k:=hk
    rw [one_div,←div_eq_inv_mul,div_le_iff₀ hc₆] at h
    nlinarith
  have hC6:C₆*(A₀*L)≤a:=calc
    C₆*(A₀*L)≤Bδ^N*Bδ^m:=mul_le_mul hC2 hAL (mul_nonneg hA0 hL0) (by positivity)
    _=Bδ^(N+m):=by rw [pow_add]
    _≤Bδ^CE:=pow_le_pow_right₀ hB1 hNMCE
    _≤a:=ha
  have hA2:A₀^2*L≤Bδ^(2*m):=by
    have he:A₀^2*L≤(A₀*L)^2:=by
      have h:=mul_le_mul_of_nonneg_left hL (show 0≤A₀^2*L by positivity)
      nlinarith
    refine he.trans ((pow_le_pow_left₀ (mul_nonneg hA0 hL0) hAL 2).trans_eq ?_)
    rw [mul_comm 2 m,pow_mul]
  have hδ2:(1/δ)^2≤Bδ^2:=pow_le_pow_left₀ (by positivity) hδB 2
  have hRaw:(2*C₆/c₈)*(A₀^2*L)*(1/δ)^2≤a:=calc
    (2*C₆/c₈)*(A₀^2*L)*(1/δ)^2≤Bδ^N*Bδ^(2*m)*Bδ^2:=by gcongr
    _=Bδ^CE:=by dsimp [CE];rw [pow_add Bδ (N+2*m) 2,pow_add Bδ N (2*m)]
    _≤a:=ha
  have hLast:2*C₆*(A₀^2*L)≤a*(c₈*δ^2):=by
    have hPos:0<c₈*δ^2:=by positivity
    apply (div_le_iff₀ hPos).1
    convert hRaw using 1
    field_simp <;> ring
  exact ⟨hAa,h32,h6,hC6,hLast⟩

/-- Genuine buffered full return at an actual moving Track scale; all
source numeric conditions are discharged by the single degree-only CE. -/
theorem actual_uniform_physical_buffered_contraction {Cξ c₈:ℝ}(hCξ:1≤Cξ)(hc₈:0<c₈)(m:ℕ):
    ∃ CE:ℕ,1≤CE∧∀{ι:Type}{d p k:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}{α:ℤ→ℂ→ℂ}
      (T:Track d k p c w α){W:Finset ℂ},(W:Set ℂ)=range (fun i=>w i 0)→
      ∀ Bδ δ A₀ L a:ℝ,2≤Bδ→0<δ→1/δ≤Bδ→1≤A₀→1≤L→Real.log (10*k)≤L→A₀*L≤Bδ^m→
      Bδ^CE≤(k:ℝ)→Bδ^CE≤a→
      ∀ ζ:ℂ,IsPrimitiveRoot ζ k→(∀i,‖(deriv (criticalIter d (c 0))^[p] (α i 0))⁻¹-ζ‖≤Cξ/k^2)→
      ScaleAt d k p (c 0) (W:Set ℂ) (fun i=>α i 0) A₀→
      (∀i,c₈*δ^2/k≤1-(‖deriv (criticalIter d (c 0))^[p] (α i 0)‖^k)⁻¹)→
      ∀P:ℤ→ℂ→ℂ,(∀i,P (i+p)=P i)→(∀i,Based (W:Set ℂ)ᶜ (α i 0) (P i))→
      ∀i,∃ I,InvLift d (c 0) (P i) (P i) (k*p) (1-a/k) I∧
        ∀ u∈ball (0:ℂ) (1-a/k),‖I u‖≤(1-c₈*δ^2/(2*k))*‖u‖:=by
  obtain ⟨c₆,C₆,hc₆,hC₆,hContract⟩:=actual_buffered_return_contraction hCξ
  obtain ⟨CE,hCE,hBudget⟩:=actual_buffered_contraction_budget hc₆ hC₆ hc₈ m
  refine ⟨CE,hCE,?_⟩
  intro ι d p k c w α T W hW Bδ δ A₀ L a hB hδ hδB hA hL hlog hAL hk ha ζ hPrim hOld hScale hDef P hPer hBased i
  obtain ⟨hAa,h32,h6,hC6,hLast⟩:=hBudget Bδ δ A₀ L k a hB hδ hδB hA hL hAL hk ha
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by have:=T.hk;omega)
  have hSmall:A₀/k≤1/32:=by rw [div_le_iff₀ hk0];nlinarith
  have cf:=make_conf T hW hA hSmall hScale hPer hBased
  have hNear:Conf.Near d k p (c 0) P (A₀/k):=(hScale P hPer hBased).2.2.2
  exact hContract d k p (c 0) (W:Set ℂ) (fun i=>α i 0) P A₀ L a (c₈*δ^2) ζ cf hA hlog hPrim hOld hNear hAa h6 hC6 hLast hDef i

end GeneralMultibrot.UnboundedMovingPhysicalContraction
