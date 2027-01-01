/- Uniform subexponential scale growth from O(log L) steps.
Degree-free pinned source Moving.lean §16. -/
module
public import GeneralMultibrot.UnboundedMovingActualMoved
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Real
namespace GeneralMultibrot.UnboundedMovingGrowth
set_option maxHeartbeats 1000000
lemma growth (N₀ : ℕ) {C A : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) : ∃ M : ℕ, ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ, (N : ℝ) ≤ N₀ + 3 * Real.log L →
    (C * L) ^ N * A * L ≤ Real.exp √L ^ M := by
  have hc := Real.log_nonneg hC
  have ha := Real.log_nonneg hA
  obtain ⟨M, hM⟩ := exists_nat_ge ((N₀ : ℝ) * Real.log C + 6 * Real.log C + 2 * N₀ + 48 + Real.log A + 2)
  refine ⟨M, fun L hL N hN => ?_⟩
  have hL0 : 0 < L := by linarith
  set ℓ := Real.log L with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hL
  set s := √L with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hL
  have hss : s * s = L := Real.mul_self_sqrt hL0.le
  have h1 : ℓ ≤ 2 * s := by
    have : ℓ = 2 * Real.log s := by rw [hℓ, ← hss, Real.log_mul (by positivity) (by positivity)]; ring
    linarith [Real.log_le_sub_one_of_pos (show 0 < s by linarith)]
  have h2 : ℓ ^ 2 ≤ 16 * s := by
    set t := √s with ht
    have ht1 : 1 ≤ t := Real.one_le_sqrt.2 hs1
    have htt : t * t = s := Real.mul_self_sqrt (by linarith)
    have : ℓ = 4 * Real.log t := by
      rw [hℓ, ← hss, ← htt, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]; ring
    have h3 : ℓ ≤ 4 * t := by linarith [Real.log_le_sub_one_of_pos (show 0 < t by linarith)]
    nlinarith
  have h4 : (N : ℝ) * (Real.log C + ℓ) + Real.log A + ℓ ≤ M * s := by
    have a1 : (N : ℝ) * (Real.log C + ℓ) ≤ (N₀ + 3 * ℓ) * (Real.log C + ℓ) := by gcongr
    have a2 : ((N₀ : ℝ) * Real.log C + 6 * Real.log C + 2 * N₀ + 48 + Real.log A + 2) * s ≤ M * s := by gcongr
    have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    nlinarith [mul_nonneg hN0 hc, mul_nonneg hN0 (sub_nonneg.2 h1), mul_nonneg hc (sub_nonneg.2 h1), mul_nonneg ha (sub_nonneg.2 hs1),
      mul_nonneg (mul_nonneg hN0 hc) (sub_nonneg.2 hs1)]
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp, Real.log_mul (by positivity) (by positivity)]
  exact h4

end GeneralMultibrot.UnboundedMovingGrowth
