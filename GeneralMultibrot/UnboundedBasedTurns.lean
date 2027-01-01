/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Source ArmLoop.lean, analytic turns after a measured based-ray seed;
independent of d. Exact outer annular and inner radial return estimates
are explicit hypotheses, not conclusions. -/
module
public import GeneralMultibrot.UnboundedArcDerivativeSum

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedArcDerivativeSum
namespace GeneralMultibrot.UnboundedBasedTurns
set_option maxHeartbeats 1500000

lemma one_sub_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]
  have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * x by linarith)
  nlinarith

/-- the turns: `N₁ = O(X)` turns to `D₁`, then the modulus contracts by `1 - c₇/k` -/
theorem turns {C₅ c₇ q:ℝ} (hc0:0<c₇) (hc1:c₇≤1) (hq0:0<q) (hq1:q<1) :
    ∃ K₄:ℝ,1≤K₄∧∀ (k:ℝ) (R:ℂ→ℂ) (hM:Map C₅ c₇ k R),
      (∀ u:ℂ,‖u‖<1→1-1/k≤‖u‖→Pick.E (R u)≤q*Pick.E u) →
      ∀ (u:ℂ) (X:ℝ),‖u‖<1→0≤X→dd 0 u≤Real.log k+X→
      ∀ y:ℝ,0≤y→∀ j:ℕ,K₄*(X+1)+K₄*y≤j →
      ‖R^[j] u‖<(1-1/k)*Real.exp (-(y/k)):=by
  have hl : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  set K := max (1 / -Real.log q) (1 / c₇) + 2 with hK
  have hK1 : 1 / -Real.log q ≤ K - 2 := by rw [hK]; linarith [le_max_left (1 / -Real.log q) (1 / c₇)]
  have hK2 : 1 / c₇ ≤ K - 2 := by rw [hK]; linarith [le_max_right (1 / -Real.log q) (1 / c₇)]
  have hK3 : 0 < 1 / c₇ := by positivity
  refine ⟨K, by linarith, fun k R hM hOuter u X hu hX hd y hy j hj => ?_⟩
  have hk2 := hM.two_le
  have hk0 : (0 : ℝ) < k := by linarith
  have h1k : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk2
  have h1k0 : 0 < 1 / k := by positivity
  set us : ℕ → ℂ := fun j => R^[j] u with hus
  have hsucc : ∀ j, us (j + 1) = R (us j) := fun j => Function.iterate_succ_apply' _ _ _
  have hlt : ∀ j, ‖us j‖ < 1 := fun j => by
    induction j with
    | zero => exact hu
    | succ j ih => rw [hsucc]; exact hM.maps _ ih
  -- the first time in `D₁`
  obtain ⟨i, hi, hiD⟩ : ∃ i : ℕ, (i : ℝ) ≤ X / -Real.log q + 1 ∧ ‖us i‖ < 1 - 1 / k := by
    set N := ⌈X / -Real.log q⌉₊ with hN
    refine ⟨N, (Nat.ceil_lt_add_one (by positivity)).le, ?_⟩
    by_contra! hcon
    have hmono : ∀ i j, us i ∈ {v : ℂ | ‖v‖ < 1 - 1 / k} → us (i + j) ∈ {v : ℂ | ‖v‖ < 1 - 1 / k} := fun i j h => by
      induction j with
      | zero => exact h
      | succ j ih =>
        rw [← add_assoc, hsucc]
        have h1 := hM.contr _ (le_of_lt ih)
        have h2 : (1 - c₇ / k) * ‖us (i + j)‖ ≤ ‖us (i + j)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (by linarith [show 0 < c₇ / k by positivity])
        exact (h1.trans h2).trans_lt ih
    have hall : ∀ i ≤ N, 1 - 1 / k ≤ ‖us i‖ := fun i hi => by
      by_contra! h
      have := hmono i (N - i) h
      rw [Nat.add_sub_cancel' hi] at this
      exact absurd this (not_lt.2 hcon)
    have hE : ∀ i ≤ N, Pick.E (us i) ≤ q ^ i * Pick.E u := fun i hi => by
      induction i with
      | zero => simp [hus]
      | succ i ih =>
        rw [hsucc]
        refine (hOuter _ (hlt i) (hall i (by omega))).trans ?_
        rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (ih (by omega)) hq0.le
    have h3 := hE N le_rfl
    have h4 : Pick.E u ≤ k * Real.exp X := by
      rw [← exp_dd_zero hu]; refine (Real.exp_le_exp.2 hd).trans ?_; rw [Real.exp_add, Real.exp_log hk0]
    have h5 : q ^ N * Real.exp X ≤ 1 := by
      have h7 : q ^ N = Real.exp (N * Real.log q) := by rw [Real.exp_nat_mul, Real.exp_log hq0]
      rw [h7, ← Real.exp_add]
      refine Real.exp_le_one_iff.2 ?_
      have h6 := Nat.le_ceil (X / -Real.log q)
      rw [div_le_iff₀ hl, ← hN] at h6; linarith
    have h6 : Pick.E (us N) ≤ k := by
      calc _ ≤ q ^ N * Pick.E u := h3
        _ ≤ q ^ N * (k * Real.exp X) := by gcongr
        _ = k * (q ^ N * Real.exp X) := by ring
        _ ≤ k * 1 := by gcongr
        _ = _ := mul_one _
    have h7 : k < Pick.E (us N) := by
      rw [Pick.E, lt_div_iff₀ (by linarith [hlt N])]
      have h8 : k * (1 - ‖us N‖) ≤ k * (1 / k) := by gcongr; linarith
      rw [mul_one_div_cancel hk0.ne'] at h8
      linarith
    linarith
  -- the later turns
  have hc7k : c₇ / k ≤ 1 / 2 := by rw [div_le_iff₀ hk0]; linarith
  have hlater : ∀ m, ‖us (i + m)‖ ≤ (1 - c₇ / k) ^ m * ‖us i‖ ∧ ‖us (i + m)‖ ≤ 1 - 1 / k := fun m => by
    induction m with
    | zero => simpa using hiD.le
    | succ m ih =>
      rw [← add_assoc, hsucc]
      have h1 := hM.contr _ ih.2
      have h0 : 0 < c₇ / k := by positivity
      refine ⟨h1.trans ?_, h1.trans ((mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans ih.2)⟩
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih.1 (by linarith)
  have hij : (i : ℝ) + y / c₇ ≤ j := by
    have h1 : X / -Real.log q ≤ (K - 2) * X := by rw [div_eq_mul_one_div, mul_comm]; gcongr
    have h2 : y / c₇ ≤ (K - 2) * y := by rw [div_eq_mul_one_div, mul_comm]; gcongr
    have : 0 ≤ (K - 2) := by linarith
    nlinarith
  have hyc : 0 ≤ y / c₇ := by positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by exact_mod_cast (by linarith : (i : ℝ) ≤ j))
  have hm : y / c₇ ≤ m := by push_cast at hij; linarith
  refine (hlater m).1.trans_lt ?_
  have h1 : (1 - c₇ / k) ^ m ≤ Real.exp (-(y / k)) := by
    calc _ ≤ Real.exp (-(c₇ / k)) ^ m := by
          gcongr
          · linarith
          · linarith [Real.add_one_le_exp (-(c₇ / k))]
      _ = Real.exp (-(c₇ / k * m)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
        rw [Real.exp_le_exp, neg_le_neg_iff]
        rw [div_le_iff₀ hc0] at hm
        rw [div_mul_eq_mul_div]; gcongr; linarith
  calc _ ≤ Real.exp (-(y / k)) * ‖us i‖ := by gcongr
    _ < Real.exp (-(y / k)) * (1 - 1 / k) := by gcongr
    _ = _ := mul_comm _ _


end GeneralMultibrot.UnboundedBasedTurns
