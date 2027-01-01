/- Private quantitative transport budget. The exact finite physical motion chain costs only exp(O(sqrt(log Q))) when the final parameter disk has polynomially small radius in log Q. Constants are independent of all orbit periods and mark counts. -/
module
public import GeneralMultibrot.ActualContainLoopChain
@[expose] public section
noncomputable section
open scoped Real
namespace GeneralMultibrot.ActualContain
open GeneralMultibrot.ActualContainLoopMotion
set_option maxHeartbeats 900000

lemma log_le_two_sqrt {x:ℝ}(hx:1≤x):Real.log x≤2*Real.sqrt x:=by
  have hs:0<Real.sqrt x:=Real.sqrt_pos.2 (by linarith)
  have hsq:Real.sqrt x ^ 2=x:=Real.sq_sqrt (by linarith)
  have h:=Real.log_le_sub_one_of_pos hs
  have he:Real.log x=2*Real.log (Real.sqrt x):=by rw [←hsq,Real.log_pow];norm_num
  linarith

/-- Uniform bound for the actual transported loop, not a period
count surrogate. `a` and exponent k are fixed by the final genuine
capture disk, `ρ` by the initial physical inverse-mark closeness. -/
theorem actual_transport_loop_budget {ρ a B₀:ℝ}(hρ:0<ρ)(ha:0<a)(hB:0≤B₀)(k:ℕ):
    ∃A:ℝ,0<A∧∀{x ε:ℝ}(hx:1≤x)(hε:0<ε)(hεmin:a/x^k≤ε)
      {m:ℕ}(hm:(m:ℝ)≤1+4/ρ*Real.log (16/ε)),
      loopFactor^(m+2)*(1+Real.exp (B₀*Real.sqrt x))-1≤Real.exp (A*Real.sqrt x):=by
  let C:=loopFactor
  have hC:1≤C:=loopFactor_ge
  have hC0:0<C:=by linarith
  let D:=|Real.log (16/a)|+2*(k:ℝ)
  let A:ℝ:=(3+4/ρ*D)*Real.log C+B₀+Real.log 2+1
  have hD:0≤D:=by dsimp [D];positivity
  have hCLog:0≤Real.log C:=Real.log_nonneg hC
  have hA:0<A:=by dsimp [A];positivity
  refine ⟨A,hA,?_⟩
  intro x ε hx hε hεmin m hm
  have hx0:0<x:=by linarith
  have hsx:1≤Real.sqrt x:=Real.le_sqrt_of_sq_le (by simpa using hx)
  have hq:16/ε≤(16/a)*x^k:=by
    have h := (div_le_iff₀ (pow_pos hx0 k)).1 hεmin
    apply (div_le_iff₀ hε).2
    calc 16=(16/a)*a:=by field_simp
      _≤(16/a)*(ε*x^k):=mul_le_mul_of_nonneg_left h (by positivity)
      _=(16/a)*x^k*ε:=by ring
  have hlog:Real.log (16/ε)≤D*Real.sqrt x:=by
    calc _≤Real.log ((16/a)*x^k):=Real.log_le_log (by positivity) hq
      _=Real.log (16/a)+(k:ℝ)*Real.log x:=by rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
      _≤|Real.log (16/a)|+2*(k:ℝ)*Real.sqrt x:=by nlinarith [le_abs_self (Real.log (16/a)),mul_le_mul_of_nonneg_left (log_le_two_sqrt hx) (Nat.cast_nonneg k)]
      _≤D*Real.sqrt x:=by dsimp [D];nlinarith [mul_nonneg (abs_nonneg (Real.log (16/a))) (sub_nonneg.2 hsx)]
  have hm':(m:ℝ)+2≤(3+4/ρ*D)*Real.sqrt x:=by
    have h:=mul_le_mul_of_nonneg_left hlog (by positivity:0≤4/ρ)
    nlinarith
  have hExpo:1+Real.exp (B₀*Real.sqrt x)≤2*Real.exp (B₀*Real.sqrt x):=by
    have h:1≤Real.exp (B₀*Real.sqrt x):=Real.one_le_exp_iff.2 (by positivity)
    linarith
  have hBound:C^(m+2)*(2*Real.exp (B₀*Real.sqrt x))≤Real.exp (A*Real.sqrt x):=by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).1
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,Nat.cast_add,Nat.cast_ofNat]
    dsimp [A]
    rw [Real.log_exp]
    have h:=mul_le_mul_of_nonneg_right hm' (Real.log_nonneg hC)
    nlinarith [mul_nonneg (Real.log_nonneg (by norm_num:1≤(2:ℝ))) (sub_nonneg.2 hsx)]
  calc _≤C^(m+2)*(1+Real.exp (B₀*Real.sqrt x)):=by dsimp [C];linarith
    _≤C^(m+2)*(2*Real.exp (B₀*Real.sqrt x)):=mul_le_mul_of_nonneg_left hExpo (by positivity)
    _≤_:=hBound

end GeneralMultibrot.ActualContain
