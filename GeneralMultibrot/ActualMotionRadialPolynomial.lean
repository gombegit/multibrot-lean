/- Polynomial cost in reciprocal boundary-distance for the exact
actual radial motion chain. -/
module
public import GeneralMultibrot.ActualMotionRadialChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1500000

/-- Actual radial dyadic time discretization with logarithmic count. -/
lemma radial_step_number {r:ℝ}(hr:0≤r)(hr1:r<1):
    ∃ m:ℕ,r≤1-((2:ℝ)^m)⁻¹∧(m:ℝ)≤Real.log (1/(1-r))/Real.log 2+1:=by
  let X:=1/(1-r)
  have hX:1≤X:=by dsimp [X];exact (le_div_iff₀ (by linarith)).2 (by linarith)
  have hX0:0<X:=by linarith
  have hlog:0<Real.log 2:=Real.log_pos one_lt_two
  let m:=⌈Real.log X/Real.log 2⌉₊
  have hm:(m:ℝ)≤Real.log X/Real.log 2+1:=(Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hX) hlog.le)).le
  have hm1:Real.log X/Real.log 2≤m:=Nat.le_ceil _
  have hPow:X≤(2:ℝ)^m:=by
    apply (Real.log_le_log_iff hX0 (by positivity)).1
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog).1 hm1
  have hi:((2:ℝ)^m)⁻¹≤X⁻¹:=inv_anti₀ hX0 hPow
  have hXi:X⁻¹=1-r:=by dsimp [X];rw [one_div,inv_inv]
  rw [hXi] at hi
  exact ⟨m,by linarith,hm⟩

/-- True relative physical length under a radial motion grows at
most polynomially in reciprocal distance to the parameter circle.
Degree and puncture count do not enter the exponent. -/
theorem actual_radial_motion_polynomial_cost:
    ∃ C:ℝ,2≤C∧∃E:ℕ,∀(M:Motion)(r:ℝ),0≤r → r<1 →
      ∀S:Set ℂ,S.Finite→S.Nonempty→∀x y:ℂ,∀γ:Path x y,∀ℓ:ℝ,0≤ℓ→Short Sᶜ (ed S) γ ℓ→
      Short (M.H r '' S)ᶜ (ed (M.H r '' S)) (γ.map (M.H r).continuous) (C*(1/(1-r))^E*(1+ℓ)):=by
  obtain ⟨K,hK,hPass⟩:=actual_radial_motion_path_cost
  let E:=⌈Real.log K/Real.log 2⌉₊
  have hE:Real.log K/Real.log 2≤E:=Nat.le_ceil _
  refine ⟨K,hK,E,?_⟩
  intro M r hr hr1 S hSf hSn x y γ ℓ hℓ hγ
  obtain ⟨m,hm,hm'⟩:=radial_step_number hr hr1
  let X:=1/(1-r)
  have hX:1≤X:=by dsimp [X];exact (le_div_iff₀ (by linarith)).2 (by linarith)
  have hX0:0<X:=by linarith
  have hK0:0<K:=by linarith
  have hlogK:0≤Real.log K:=Real.log_nonneg (by linarith)
  have hlogX:0≤Real.log X:=Real.log_nonneg hX
  have hlog2:0<Real.log 2:=Real.log_pos one_lt_two
  have hNum:K^m≤K*X^E:=by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).1
    rw [Real.log_pow,Real.log_mul hK0.ne' (by positivity),Real.log_pow]
    have he:(Real.log X/Real.log 2)*Real.log K≤(E:ℝ)*Real.log X:=by
      calc _=(Real.log K/Real.log 2)*Real.log X:=by ring
        _≤_:=mul_le_mul_of_nonneg_right hE hlogX
    have hM:=mul_le_mul_of_nonneg_right hm' hlogK
    dsimp [X] at he ⊢
    linarith
  exact (hPass M r hr hr1 m hm S hSf hSn x y γ ℓ hℓ hγ).mono
    (mul_le_mul_of_nonneg_right hNum (by linarith))

end GeneralMultibrot.ActualMotionQuasisymmetry
