/- Copyright (c) 2026 Kaarel Kurik and contributors, Apache-2.0.
Degree-d port of the actual center-return Stolz orbit estimates from
MLC/CenterArc.lean pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
The boundary Julia factor is d (not 2), and the constants are uniform
with d fixed and all satellite periods arbitrary. -/
module
public import GeneralMultibrot.UnboundedCenterHeights
public import GeneralMultibrot.UnboundedArcDerivativeSum
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedCenterPick
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
namespace GeneralMultibrot.UnboundedCenterGeometry.Data
set_option maxHeartbeats 3000000
variable [Deg : CuspDegree]
variable {C : ℝ}
/-- the return is a map as in the exact center-return estimates -/
theorem map (hC : 1 ≤ C) : ∃ C₅ c : ℝ, 1 ≤ C₅ ∧ 0 < c ∧ c ≤ 1 ∧ ∀ (D : Data C) (i : ℤ), UnboundedArcDerivativeSum.Map C₅ c D.k (D.R i) := by
  obtain ⟨C₅, hC₅, h1⟩ := lemma_6_4 hC
  obtain ⟨c, hc, hc1, h2⟩ := lemma_6_7b hC
  exact ⟨C₅, c, hC₅, hc, hc1, fun D i => ⟨by exact_mod_cast D.two_le, D.diff _ _, D.maps _ _, D.zero _ _, h1 D i, h2 D i⟩⟩

/-- a bounded number of returns leads into `D₁`, near the end -/
lemma enter (hC : 1 ≤ C) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) : ∃ (N : ℕ) (A' : ℝ), 1 ≤ A' ∧ ∀ (D : Data C) (i : ℤ) (u : ℂ),
    ‖u‖ < 1 → ‖D.η i - u‖ ≤ A / D.k → 1 / (B * D.k) ≤ 1 - ‖u‖ →
      ‖(D.R i)^[N] u‖ ≤ 1 - 1 / D.k ∧ ∀ j ≤ N, ‖D.η i - (D.R i)^[j] u‖ ≤ A' / D.k := by
  have hdR : (2:ℝ)≤Deg.d := by exact_mod_cast Deg.hd
  obtain ⟨q, hq0, hq1, h67⟩ := lemma_6_7a hC le_rfl
  obtain ⟨C₅, c, -, -, -, hmap⟩ := map hC
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (2 * B) by positivity) hq1
  have hseq : ∀ N : ℕ, ∃ A' : ℝ, 1 ≤ A' ∧ ∀ (D : Data C) (i : ℤ) (u : ℂ), ‖u‖ < 1 → ‖D.η i - u‖ ≤ A / D.k →
      1 / (B * D.k) ≤ 1 - ‖u‖ → ∀ j ≤ N, ‖D.η i - (D.R i)^[j] u‖ ≤ A' / D.k := by
    intro N
    induction N with
    | zero => exact ⟨A, hA, fun D i u _ h _ j hj => by rw [Nat.le_zero.1 hj]; exact h⟩
    | succ N ih =>
      obtain ⟨A₁, hA₁, h1⟩ := ih
      refine ⟨2*(Deg.d:ℝ)*A₁^2*B, by
        have hh : A₁ ≤ A₁^2 := le_self_pow₀ hA₁ (n:=2) (by norm_num)
        have hhh : A₁≤A₁^2*B := hh.trans (le_mul_of_one_le_right (sq_nonneg A₁) hB)
        have hddd : 1≤2*(Deg.d:ℝ) := by linarith
        exact hA₁.trans (hhh.trans (calc A₁^2*B = 1*(A₁^2*B) := by ring
          _ ≤ (2*(Deg.d:ℝ))*(A₁^2*B) := mul_le_mul_of_nonneg_right hddd (by positivity)
          _ = _ := by ring)), fun D i u hu hu1 hu2 j hj => ?_⟩
      have hk0 := D.k_pos
      have hAA : A₁ ≤ 2*(Deg.d:ℝ)*A₁^2*B := by
        calc A₁ ≤ A₁^2 := le_self_pow₀ hA₁ (n:=2) (by norm_num)
          _ ≤ A₁^2*B := le_mul_of_one_le_right (sq_nonneg A₁) hB
          _ = 1*(A₁^2*B) := by ring
          _ ≤ (2*(Deg.d:ℝ))*(A₁^2*B) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
      rcases Nat.lt_or_ge j (N + 1) with hlt | hge
      · exact (h1 D i u hu hu1 hu2 j (by omega)).trans (div_le_div_of_nonneg_right hAA hk0.le)
      · obtain rfl : j = N + 1 := by omega
        have h2 := h1 D i u hu hu1 hu2 N le_rfl
        have hM := hmap D i
        have h3 := hM.iter_maps N hu
        have h4 := hM.anti hu (Nat.zero_le N)
        rw [Function.iterate_succ_apply']
        set v := (D.R i)^[N] u with hv
        have h5 := D.julia i le_rfl h3
        rw [per_congr D.η_per (i := i) (j := i - (D.k * D.nm : ℕ)) ⟨-1, by ring⟩] at h5
        change ‖D.η i - D.R i v‖ ^ 2 * (1 - ‖v‖ ^ 2) ≤ (Deg.d:ℝ) * ‖D.η i - v‖ ^ 2 * (1 - ‖D.R i v‖ ^ 2) at h5
        have h6 := hM.maps v h3
        set X := ‖D.η i - D.R i v‖ with hX
        have hX0 : 0 ≤ X := norm_nonneg _
        have h7 : 1 - ‖D.R i v‖ ^ 2 ≤ 2 * X := by
          have := norm_sub_norm_le (D.η i) (D.R i v)
          rw [D.norm_η] at this
          nlinarith [norm_nonneg (D.R i v)]
        have h8 : 1 / (B * D.k) ≤ 1 - ‖v‖ ^ 2 := by
          have : ‖v‖ ≤ ‖u‖ := h4
          nlinarith [norm_nonneg v]
        have h9 : X ^ 2 * (1 / (B * D.k)) ≤ (Deg.d:ℝ) * (A₁ / D.k) ^ 2 * (2 * X) := by
          calc _ ≤ X ^ 2 * (1 - ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h8 (sq_nonneg _)
            _ ≤ _ := h5
            _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by positivity)) h7
              (pos h6).le (by positivity)
        by_contra! hlt
        have hXp : 0 < X := lt_trans (by positivity) hlt
        have h10 : X * (1 / (B * D.k)) ≤ 2*(Deg.d:ℝ) * (A₁ / D.k) ^ 2 := by
          refine le_of_mul_le_mul_left ?_ hXp
          calc _ = X ^ 2 * (1 / (B * D.k)) := by ring
            _ ≤ _ := h9
            _ = _ := by ring
        have h11 : 2*(Deg.d:ℝ) * (A₁ / D.k) ^ 2 = 2*(Deg.d:ℝ) * A₁ ^ 2 * B / D.k * (1 / (B * D.k)) := by field_simp
        rw [h11] at h10
        exact absurd (le_of_mul_le_mul_right h10 (by positivity)) (not_le.2 hlt)
  obtain ⟨A', hA', h1⟩ := hseq N
  refine ⟨N, A', hA', fun D i u hu hu1 hu2 => ⟨?_, h1 D i u hu hu1 hu2⟩⟩
  have hk0 := D.k_pos
  have hk2 : (2 : ℝ) ≤ D.k := by exact_mod_cast D.two_le
  have hM := hmap D i
  by_contra! hlt
  have h2 : ∀ j ≤ N, E ((D.R i)^[j] u) ≤ q ^ j * E u := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (h67 D i (by linarith) _ (hM.iter_maps j hu) (hlt.le.trans (hM.anti hu (by omega)))).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) hq0.le)
  have h3 := h2 N le_rfl
  have hn := hM.iter_maps N hu
  have h1k : 1 / (D.k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk2
  have h4 : (D.k : ℝ) ≤ E ((D.R i)^[N] u) := by
    rw [E, le_div_iff₀ (by linarith)]
    have : (D.k : ℝ) * (1 - ‖(D.R i)^[N] u‖) ≤ D.k * (1 / D.k) := mul_le_mul_of_nonneg_left (by linarith) hk0.le
    rw [mul_one_div_cancel hk0.ne'] at this
    linarith [norm_nonneg ((D.R i)^[N] u)]
  have h5 : E u ≤ 2 * (B * D.k) := by
    rw [E, div_le_iff₀ (by linarith)]
    have : (B * D.k) * (1 / (B * D.k)) ≤ (B * D.k) * (1 - ‖u‖) := mul_le_mul_of_nonneg_left hu2 (by positivity)
    rw [mul_one_div_cancel (by positivity)] at this
    linarith
  have h6 : q ^ N * E u < D.k := by
    calc _ ≤ q ^ N * (2 * (B * D.k)) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ < 1 / (2 * B) * (2 * (B * D.k)) := mul_lt_mul_of_pos_right hN (by positivity)
      _ = _ := by field_simp
  linarith

/-- the orbit of a point near the end stays in a Stolz angle -/
lemma stolz (hC : 1 ≤ C) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (D : Data C) (i : ℤ) (u : ℂ),
    ‖u‖ < 1 → ‖D.η i - u‖ ≤ A / D.k → 1 / (B * D.k) ≤ 1 - ‖u‖ →
      ∀ j, ‖D.η i - (D.R i)^[j] u‖ ≤ K * (1 - ‖(D.R i)^[j] u‖) := by
  obtain ⟨N, A', hA', h1⟩ := enter hC hA hB
  obtain ⟨C₅, c, hC₅, hc, hc1, hmap⟩ := map hC
  have hT : 0 ≤ 2 * C₅ / c := by positivity
  refine ⟨A' * B + 2 * C₅ / c + 4, by nlinarith, fun D i u hu hu1 hu2 j => ?_⟩
  have hk0 := D.k_pos
  have hM := hmap D i
  obtain ⟨h2, h3⟩ := h1 D i u hu hu1 hu2
  have hdef : ∀ j, 1 - ‖u‖ ≤ 1 - ‖(D.R i)^[j] u‖ := fun j => sub_le_sub_left (hM.anti hu (Nat.zero_le j)) 1
  have hAB : A' ≤ A' * B := le_mul_of_one_le_right (by linarith) hB
  rcases le_total j N with hj | hj
  · have h4 := (h3 j hj)
    have h5 : A' / D.k = A' * B * (1 / (B * D.k)) := by field_simp
    rw [h5] at h4
    have h6 : 1 / (B * D.k) ≤ 1 - ‖(D.R i)^[j] u‖ := hu2.trans (hdef j)
    have h7 : 0 ≤ 1 / (B * D.k) := by positivity
    calc _ ≤ A' * B * (1 / (B * D.k)) := h4
      _ ≤ (A' * B + 2 * C₅ / c + 4) * (1 - ‖(D.R i)^[j] u‖) := mul_le_mul (by linarith) h6 h7 (by positivity)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm, Function.iterate_add_apply]
    set v := (D.R i)^[N] u with hv
    have hv1 : ‖v‖ < 1 := hM.iter_maps N hu
    by_cases hall : ∀ l < m, 1 / 2 ≤ ‖(D.R i)^[l] v‖
    · have h4 := hM.deficit hc h2 m hall
      have h5 : ∀ m : ℕ, ‖D.η i - (D.R i)^[m] v‖ ≤ (A' + m * C₅) / D.k := by
        intro m
        induction m with
        | zero => simpa using h3 N le_rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          have h6 := hM.near _ ((hM.anti hv1 (Nat.zero_le m)).trans h2)
          have e : D.η i - D.R i ((D.R i)^[m] v) = (D.η i - (D.R i)^[m] v) - (D.R i ((D.R i)^[m] v) - (D.R i)^[m] v) := by ring
          rw [e]
          refine (norm_sub_le _ _).trans ((add_le_add ih h6).trans_eq ?_)
          push_cast; ring
      have h7 : 1 / D.k + c / (2 * D.k) * m ≤ 1 - ‖(D.R i)^[m] v‖ := by linarith
      refine (h5 m).trans ?_
      calc (A' + m * C₅) / D.k = A' * (1 / D.k) + 2 * C₅ / c * (c / (2 * D.k) * m) := by field_simp
        _ ≤ (A' * B + 2 * C₅ / c + 4) * (1 / D.k) + (A' * B + 2 * C₅ / c + 4) * (c / (2 * D.k) * m) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
        _ = (A' * B + 2 * C₅ / c + 4) * (1 / D.k + c / (2 * D.k) * m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
    · push Not at hall
      obtain ⟨l, hl, hl1⟩ := hall
      have h4 := hM.anti hv1 hl.le
      have h5 : ‖D.η i - (D.R i)^[m] v‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [D.norm_η]; linarith [hM.iter_maps m hv1]
      have h6 : (0 : ℝ) ≤ A' * B := by positivity
      nlinarith


end GeneralMultibrot.UnboundedCenterGeometry.Data
