/- Transparent power/logarithm interface for the degree-only large-prior
capture and actual loop bounds. -/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section
noncomputable section
open Set Filter Topology
namespace GeneralMultibrot.UnboundedActualLargePriorPower

lemma prior_log_of_power {θ:ℝ}{Q k:ℕ}(hθ:0<θ)(hQ:10≤Q)(hk:(Q:ℝ)^θ≤(k:ℝ)):
    (θ/2)*Real.log (10*(Q:ℝ))≤Real.log (k:ℝ):=by
  have hQ10:(10:ℝ)≤Q:=by exact_mod_cast hQ
  have hQ0:0<(Q:ℝ):=by linarith
  have h1:=Real.log_le_log (by norm_num:0<(10:ℝ)) hQ10
  have h2:=Real.log_le_log (Real.rpow_pos_of_pos hQ0 θ) hk
  rw [Real.log_rpow hQ0] at h2
  rw [Real.log_mul (by norm_num) hQ0.ne']
  nlinarith only [h2,mul_le_mul_of_nonneg_left h1 hθ.le]

lemma separation_log_of_power {b δ:ℝ}{Q:ℕ}(hb:0≤b)(hQ:1≤Q)(hδ:(Q:ℝ)^(-b)≤δ):
    Real.log (1/δ)≤b*Real.log (10*(Q:ℝ)):=by
  have hQ0:0<(Q:ℝ):=by exact_mod_cast (show 0<Q by omega)
  have h2:=Real.log_le_log (Real.rpow_pos_of_pos hQ0 (-b)) hδ
  rw [Real.log_rpow hQ0] at h2
  rw [one_div,Real.log_inv,Real.log_mul (by norm_num) hQ0.ne']
  nlinarith only [h2,mul_nonneg hb (Real.log_nonneg (by norm_num:1≤(10:ℝ)))]

lemma capture_cost_power {A b δ:ℝ}{Q:ℕ}(hA:0≤A)(hb:0≤b)(hQ:1≤Q)
    (hv:Real.log (1/δ)≤b*Real.log (10*(Q:ℝ))):
    Real.exp (A*(Real.sqrt (Real.log (10*(Q:ℝ)))+Real.log (1/δ)))≤
      Real.exp (A*Real.sqrt (Real.log (10*(Q:ℝ))))*(10*(Q:ℝ))^(A*b):=by
  have hQ0:0<(Q:ℝ):=by exact_mod_cast (show 0<Q by omega)
  rw [Real.rpow_def_of_pos (show 0<10*(Q:ℝ) by positivity),←Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith only [mul_le_mul_of_nonneg_left hv hA]

lemma fixed_separation_eventually {b δ:ℝ}(hb:0<b)(hδ:0<δ)(hδ1:δ≤1):
    ∃ Q₀:ℕ,∀Q≥Q₀,Real.log (1/δ)≤b*Real.log (10*(Q:ℝ)):=by
  let Q₀:ℕ:=⌈Real.exp (Real.log (1/δ)/b)/10+1⌉₊
  refine ⟨Q₀,?_⟩
  intro Q hQ
  have h:(Real.exp (Real.log (1/δ)/b)/10+1)≤(Q:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast hQ)
  have hQ0:0<(Q:ℝ):=by linarith [Real.exp_pos (Real.log (1/δ)/b)]
  have hh:Real.log (1/δ)/b≤Real.log (10*(Q:ℝ)):=(Real.le_log_iff_exp_le (by positivity)).2 (by linarith)
  simpa only [mul_comm] using (div_le_iff₀ hb).1 hh

end GeneralMultibrot.UnboundedActualLargePriorPower
