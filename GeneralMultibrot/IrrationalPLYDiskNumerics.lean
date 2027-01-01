/-
Degree-neutral logarithmic PLY disk arithmetic near an irrational
unit multiplier, adapted from Kaarel Kurik MLC/BdC.lean, pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
Arbitrary integer rotation numerator, all positive denominators.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.Normed.Module.Basic
@[expose] public section
open Set Filter Topology Metric Complex
open scoped Real
noncomputable section
namespace GeneralMultibrot.IrrationalPLYDiskNumerics
set_option maxHeartbeats 1400000
variable {lam : ℂ}

/-- the disks of Yoccoz's inequality near a number that is not a root of unity -/
theorem irrational_disk_small {C : ℝ} (hC : 0 < C) (h1 : ‖lam‖ = 1) (h2 : ∀ k : ℕ, 0 < k → lam ^ k ≠ 1) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (a : ℤ) (q : ℕ), 0 < q →
    (∃ L : ℂ, ‖exp L - lam‖ < δ ∧ ‖L - 2 * Real.pi * I * (a / q)‖ ^ 2 ≤ C / q * L.re) → 2 ≤ q ∧ ∀ L : ℂ, ‖L - 2 * Real.pi * I * (a / q)‖ ^ 2 ≤ C / q * L.re → ‖exp L - lam‖ < ε := by
  have hexp : ∀ e > 0, ∃ η > 0, ∀ w : ℂ, ‖w‖ < η → ‖exp w - 1‖ < e := fun e he => by
    obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 (continuous_exp.continuousAt (x := (0 : ℂ))) e he
    exact ⟨η, hη, fun w hw => by have := h (x := w) (by rwa [dist_zero_right]); rwa [exp_zero, dist_eq_norm] at this⟩
  obtain ⟨η, hη, a1⟩ := hexp (ε / 2) (by positivity)
  obtain ⟨Q, hQ⟩ := exists_nat_gt (max 1 (C / η))
  have hQ1 : (1 : ℝ) < Q := (le_max_left _ _).trans_lt hQ
  have hQ2 : C / η < Q := (le_max_right _ _).trans_lt hQ
  obtain ⟨κ, hκ, a2⟩ := Metric.eventually_nhds_iff.1 (((continuous_pow Q.factorial).continuousAt (x := lam)).eventually_ne (h2 _ Q.factorial_pos))
  set κ' := min κ (ε / 2) with hκ'
  have hκ0 : 0 < κ' := lt_min hκ (by positivity)
  obtain ⟨η₂, hη₂, a3⟩ := hexp (κ' / 2) (by positivity)
  refine ⟨min (κ' / 2) (η₂ ^ 2 / (2 * C)), lt_min (by positivity) (by positivity), ?_⟩
  rintro a q hq ⟨L, b1, b2⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set u : ℂ := 2 * Real.pi * I * (a / q) with hu
  set E : ℂ := exp u with hE
  have hure : u.re = 0 := by
    have : u = ((2 * Real.pi * (a / q) : ℝ) : ℂ) * I := by rw [hu]; push_cast; ring
    rw [this]; simp
  have hE1 : ‖E‖ = 1 := by rw [hE, norm_exp, hure, Real.exp_zero]
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hEq : E ^ q = 1 := by
    rw [hE, ← exp_nat_mul, hu, show (q : ℂ) * (2 * Real.pi * I * (a / q)) = a * (2 * Real.pi * I) by field_simp]
    exact exp_int_mul_two_pi_mul_I a
  have hd : ∀ L : ℂ, ‖exp L - E‖ = ‖exp (L - u) - 1‖ := fun L => by
    rw [show exp L - E = E * (exp (L - u) - 1) by rw [exp_sub, hE]; field_simp [exp_ne_zero], norm_mul, hE1, one_mul]
  -- `E` is near `lam`
  have b3 : L.re ≤ η₂ ^ 2 / (2 * C) := by
    have h3 : ‖exp L‖ ≤ 1 + ‖exp L - lam‖ := by
      have := norm_add_le lam (exp L - lam); rwa [add_sub_cancel, h1] at this
    rw [norm_exp] at h3
    have h4 := Real.add_one_le_exp L.re
    have h5 := b1.trans_le (min_le_right _ _)
    linarith
  have b4 : ‖L - u‖ < η₂ := by
    have h3 : 0 ≤ L.re := by
      by_contra! h
      have : C / q * L.re < 0 := mul_neg_of_pos_of_neg (by positivity) h
      nlinarith [sq_nonneg ‖L - u‖]
    have h4 : C / q ≤ C := div_le_self hC.le hq1
    have h5 : C * L.re ≤ η₂ ^ 2 / 2 := by
      calc C * L.re ≤ C * (η₂ ^ 2 / (2 * C)) := mul_le_mul_of_nonneg_left b3 hC.le
        _ = η₂ ^ 2 / 2 := by field_simp
    have h6 : ‖L - u‖ ^ 2 < η₂ ^ 2 := by nlinarith [sq_pos_of_pos hη₂, mul_le_mul_of_nonneg_right h4 h3]
    exact lt_of_pow_lt_pow_left₀ 2 hη₂.le h6
  have b5 : ‖E - lam‖ < κ' := by
    have h3 := norm_sub_le_norm_sub_add_norm_sub E (exp L) lam
    rw [norm_sub_rev E (exp L), hd] at h3
    have := a3 _ b4; have := b1.trans_le (min_le_left _ _)
    linarith
  have b6 : Q < q := by
    by_contra! h
    refine a2 (y := E) (by rw [dist_eq_norm]; exact b5.trans_le (min_le_left _ _)) ?_
    obtain ⟨j, hj⟩ := Nat.dvd_factorial hq h
    rw [hj, pow_mul, hEq, one_pow]
  have b7 : (Q : ℝ) < q := by exact_mod_cast b6
  refine ⟨by have : (1 : ℝ) < q := by linarith
             have : 1 < q := by exact_mod_cast this
             omega, fun L' hL' => ?_⟩
  have b8 : ‖L' - u‖ < η := by
    have h3 : L'.re ≤ ‖L' - u‖ := by have := (le_abs_self _).trans (abs_re_le_norm (L' - u)); rwa [sub_re, hure, sub_zero] at this
    have h4 : ‖L' - u‖ ≤ C / q := by
      by_contra! h
      have h5 : 0 < ‖L' - u‖ := lt_trans (by positivity) h
      have h6 : C / q * L'.re ≤ C / q * ‖L' - u‖ := mul_le_mul_of_nonneg_left h3 (by positivity)
      nlinarith
    refine h4.trans_lt ?_
    rw [div_lt_iff₀ hq0]
    rw [div_lt_iff₀ hη] at hQ2
    nlinarith
  have h3 := norm_sub_le_norm_sub_add_norm_sub (exp L') E lam
  rw [hd] at h3
  have := a1 _ b8; have := b5.trans_le (min_le_right _ _)
  linarith

end GeneralMultibrot.IrrationalPLYDiskNumerics
