/- Degree-neutral source by Kaarel Kurik, mandelbrot-mlc, Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; Passage.lean lines 3667-4088.
Explicit general family of analytic returns, not a quadratic identity. -/
module
public import GeneralMultibrot.PassageMiddle

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory Function
open scoped Real Interval
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false

namespace GeneralMultibrot.Passage
/-! ## Proposition 16.9 -/

/-- `1/n² ≤ 1/(n-1) - 1/n`. -/
lemma tele {C x : ℝ} (hC : 0 < C) (hx : 1 < x) : C / x ^ 2 ≤ C * (1 / (x - 1) - 1 / x) := by
  have h1 : 0 < x - 1 := by linarith
  have e : C * (1 / (x - 1) - 1 / x) = C / ((x - 1) * x) := by
    field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_left hC.le (by positivity) (by nlinarith)

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

omit H in
/-- The iterated incoming transitions, from the turn `j` to the turn `m` (first half of Step 2). -/
lemma incoming {C : ℝ} (hC : 0 < C) {i : ι} {j₀ : ℕ} {v : ℂ}
    (hT : ∀ j : ℕ, j₀ ≤ j → ‖j * v‖ ≤ cw → ∀ β : ℂ, ‖β‖ < j / 200 →
      ‖(S i).chiP j β v‖ ≤ C / j ^ 2 ∧ (S i).F v ((S i).ch j v ((S i).xin j β v))
        = (S i).ch (j + 1) v ((S i).xin (j + 1) (β + (S i).chiP j β v) v))
    {j m : ℕ} (hj : j₀ ≤ j) (hj2 : 2 ≤ j) (hjC : 1600 * C ≤ j) (hmv : ‖m * v‖ ≤ cw) {β : ℂ}
    (hβ : ‖β‖ ≤ j / 400) : ∀ k : ℕ, j + k ≤ m → ∃ β' : ℂ,
      ‖β' - β‖ ≤ C * (1 / ((j : ℝ) - 1) - 1 / ((j + k : ℕ) - 1 : ℝ)) ∧
      ((S i).F v)^[k] ((S i).ch j v ((S i).xin j β v))
        = (S i).ch (j + k) v ((S i).xin (j + k) β' v) := by
  have hj2' : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hsm : C * (1 / ((j : ℝ) - 1)) ≤ j / 800 := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]; nlinarith
  intro k
  induction k with
  | zero => intro _; exact ⟨β, by simp, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨β', h1, h2⟩ := ih (by omega)
    have hkj : (j : ℝ) ≤ ((j + k : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h3 : 0 < 1 / (((j + k : ℕ) : ℝ) - 1) := by
      have : (0 : ℝ) < ((j + k : ℕ) : ℝ) - 1 := by linarith
      positivity
    have h4 : ‖β'‖ < ((j + k : ℕ) : ℝ) / 200 := by
      have h5 := norm_le_norm_add_norm_sub' β' β
      have h6 : C * (1 / ((j : ℝ) - 1) - 1 / (((j + k : ℕ) : ℝ) - 1)) ≤ j / 800 := by
        rw [mul_sub]
        have : 0 < C * (1 / (((j + k : ℕ) : ℝ) - 1)) := by positivity
        linarith
      linarith
    have h7 : ‖((j + k : ℕ) : ℂ) * v‖ ≤ cw := by
      refine le_trans ?_ hmv
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + k ≤ m)) (norm_nonneg _)
    obtain ⟨h8, h9⟩ := hT (j + k) (by omega) h7 β' h4
    refine ⟨β' + (S i).chiP (j + k) β' v, ?_, ?_⟩
    · have h10 := tele hC (x := ((j + k : ℕ) : ℝ)) (by linarith)
      have e : β' + (S i).chiP (j + k) β' v - β = (β' - β) + (S i).chiP (j + k) β' v := by ring
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add h1 (h8.trans h10)).trans (le_of_eq ?_))
      push_cast; ring
    · rw [Function.iterate_succ_apply', h2, h9]; rfl

omit H in
/-- The iterated outgoing transitions, from the turn `m` down to the turn `l` (Step 3). -/
lemma outgoing {C : ℝ} (hC : 0 < C) {i : ι} {j₀ : ℕ} {v : ℂ}
    (hT : ∀ j : ℕ, j₀ ≤ j → ‖j * v‖ ≤ cw → ∀ β : ℂ, ‖β‖ < j / 200 →
      ‖(S i).chiM j β v‖ ≤ C / j ^ 2 ∧ (S i).F v ((S i).ch j v ((S i).xout j β v))
        = (S i).ch (j - 1) v ((S i).xout (j - 1) (β + (S i).chiM j β v) v))
    {l m : ℕ} (hl : j₀ ≤ l) (hl2 : 2 ≤ l) (hlC : 1600 * C ≤ l) (hmv : ‖m * v‖ ≤ cw) {b : ℂ}
    (hb : ‖b‖ ≤ l / 400) : ∀ k : ℕ, l + k ≤ m → ∃ b' : ℂ,
      ‖b' - b‖ ≤ C * (1 / ((m - k : ℕ) : ℝ) - 1 / m) ∧
      ((S i).F v)^[k] ((S i).ch m v ((S i).xout m b v))
        = (S i).ch (m - k) v ((S i).xout (m - k) b' v) := by
  have hl2' : (2 : ℝ) ≤ l := by exact_mod_cast hl2
  intro k
  induction k with
  | zero => intro _; exact ⟨b, by simp, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨b', h1, h2⟩ := ih (by omega)
    have hkl : (l : ℝ) + 1 ≤ ((m - k : ℕ) : ℝ) := by exact_mod_cast (by omega : l + 1 ≤ m - k)
    have hmpos : (0 : ℝ) < m := by
      have : 0 < m := by omega
      exact_mod_cast this
    have h4 : ‖b'‖ < ((m - k : ℕ) : ℝ) / 200 := by
      have h5 := norm_le_norm_add_norm_sub' b' b
      have h6 : C * (1 / ((m - k : ℕ) : ℝ) - 1 / m) ≤ l / 800 := by
        rw [mul_sub]
        have h7 : 0 < C * (1 / (m : ℝ)) := by positivity
        have h8 : C * (1 / ((m - k : ℕ) : ℝ)) ≤ l / 800 := by
          rw [mul_one_div, div_le_iff₀ (by linarith)]; nlinarith
        linarith
      linarith
    have h7 : ‖((m - k : ℕ) : ℂ) * v‖ ≤ cw := by
      refine le_trans ?_ hmv
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m k) (norm_nonneg _)
    obtain ⟨h8, h9⟩ := hT (m - k) (by omega) h7 b' h4
    have e1 : m - (k + 1) = m - k - 1 := by omega
    have e2 : ((m - (k + 1) : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) - 1 := by
      rw [e1, Nat.cast_sub (by omega)]; simp
    refine ⟨b' + (S i).chiM (m - k) b' v, ?_, ?_⟩
    · have h10 := tele hC (x := ((m - k : ℕ) : ℝ)) (by linarith)
      have e : b' + (S i).chiM (m - k) b' v - b = (b' - b) + (S i).chiM (m - k) b' v := by ring
      rw [e, e2]
      refine (norm_add_le _ _).trans ((add_le_add h1 (h8.trans h10)).trans (le_of_eq ?_))
      ring
    · rw [Function.iterate_succ_apply', h2, h9, e1]

set_option maxHeartbeats 1000000 in
/-- **Proposition 16.9(a)**, with the constants in the form used for (b). -/
lemma passage_a : ∃ c₂ C : ℝ, ∃ l₀ k₀ : ℕ, 0 < c₂ ∧ c₂ ≤ 1 / 100 / 4 ∧ 0 < C ∧
    ∀ i, k₀ ≤ (S i).k → ∀ q j l : ℕ, l₀ ≤ l → l ≤ j → (j : ℝ) ≤ c₂ * q → ∀ v τ : ℂ,
      2 * π * I / v = q + τ → ‖τ‖ ≤ c₂ * j →
      1 ≤ l ∧ (∀ n : ℕ, n = j ∨ n = l → ‖n * v‖ ≤ cw ∧
        ∀ w : ℂ, ‖n * w‖ ≤ 2 * cw → ‖w‖ < r ∧ Est (S i) n w (1 / 400)) ∧
      ∀ β : ℂ, ‖β‖ ≤ c₂ * j → ‖τ - β‖ ≤ c₂ * l →
        ∃ y ∈ ball (-1 / 2 : ℂ) (1 / 200),
          ((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v)) = (S i).ch l v y ∧
          ‖(S i).bx l v y - (τ - β)‖ ≤ C / l := by
  have hcw := cw_pos
  have hπ := Real.pi_pos
  set ε := min (1 / 1000) (cw / (8 * π)) with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 1000 := min_le_left _ _
  have hεc : 4 * π * ε ≤ cw := by
    have : ε ≤ cw / (8 * π) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨C₉, κ, hC₉, hκ, k₁, q₀, hmid⟩ := middle H hε (by linarith) hεc
  obtain ⟨C₈, hC₈, k₂, j₂, hj₂, h8⟩ := lemma_16_8 H
  obtain ⟨k₃, j₃, hj₃, hest⟩ := exists_est H (δ := 1 / 400) (by norm_num)
  set c₂ := min (1 / 800) (min (ε / 2) κ) with hc₂
  have hc0 : 0 < c₂ := by positivity
  have hc1 : c₂ ≤ 1 / 800 := min_le_left _ _
  have hc2 : c₂ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c₂ ≤ κ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 * C₈ / κ)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1600 * (C₉ + 3 * C₈))
  refine ⟨c₂, C₉ + 3 * C₈, max (max j₂ j₃) (max (max n₁ n₂) (max q₀ 2)), max k₁ (max k₂ k₃), hc0,
    by linarith, by positivity, fun i hi q j l hl hlj hjq v τ hv hτ => ?_⟩
  simp only [max_le_iff] at hi hl
  obtain ⟨hi1, hi2, hi3⟩ := hi
  obtain ⟨⟨hl1, hl2⟩, ⟨hl3, hl4⟩, hl5, hl6⟩ := hl
  have hl2' : (2 : ℝ) ≤ l := by exact_mod_cast hl6
  have hlj' : (l : ℝ) ≤ j := by exact_mod_cast hlj
  have hlpos : (0 : ℝ) < l := by linarith
  have hjpos : (0 : ℝ) < j := by linarith
  have hjq' : (j : ℝ) ≤ q := by
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  have hqpos : (0 : ℝ) < q := by linarith
  have hlC : 1600 * (C₉ + 3 * C₈) ≤ l := hn₂.le.trans (by exact_mod_cast hl4)
  have hlκ : 2 * C₈ ≤ κ * l := by
    have h1 : 2 * C₈ / κ < l := hn₁.trans_le (by exact_mod_cast hl3)
    rw [div_lt_iff₀ hκ] at h1; linarith
  have hv' : v = 2 * π * I / (q + τ) := by
    rw [← hv]; field_simp [tpi_ne]
  have hτq : ‖τ‖ ≤ κ * q := by
    calc ‖τ‖ ≤ c₂ * j := hτ
      _ ≤ κ * q := mul_le_mul hc3 hjq' hjpos.le hκ.le
  set m := ⌊ε * q⌋₊ with hm
  obtain ⟨m1, m2, m3, hmid'⟩ := hmid i hi1 q (by
    have : j ≤ q := by exact_mod_cast hjq'
    omega) τ hτq v hv' m hm
  have hjm' : (j : ℝ) ≤ m := by nlinarith
  have hjm : j ≤ m := by exact_mod_cast hjm'
  have hmpos : (0 : ℝ) < m := by linarith
  have hsmall : ∀ n : ℕ, n ≤ m → ‖(n : ℂ) * v‖ ≤ cw := by
    intro n hn
    refine le_trans ?_ m3
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (norm_nonneg _)
  refine ⟨by omega, ?_, fun β hβ hβτ => ?_⟩
  · rintro n (rfl | rfl)
    · exact ⟨hsmall _ hjm, hest i hi3 _ (by omega)⟩
    · exact ⟨hsmall _ (hlj.trans hjm), hest i hi3 _ (by omega)⟩
  have hTP := fun (n : ℕ) (hn : j₂ ≤ n) (hnv : ‖(n : ℂ) * v‖ ≤ cw) (β : ℂ) (hβ : ‖β‖ < n / 200) =>
    (⟨((h8 i hi2 n hn v hnv).1.1 β (by linarith)).1,
      ((h8 i hi2 n hn v hnv).1.2 β (by linarith)).2.2⟩ :
      ‖(S i).chiP n β v‖ ≤ C₈ / n ^ 2 ∧ (S i).F v ((S i).ch n v ((S i).xin n β v))
        = (S i).ch (n + 1) v ((S i).xin (n + 1) (β + (S i).chiP n β v) v))
  have hTM := fun (n : ℕ) (hn : j₂ ≤ n) (hnv : ‖(n : ℂ) * v‖ ≤ cw) (β : ℂ) (hβ : ‖β‖ < n / 200) =>
    (⟨((h8 i hi2 n hn v hnv).2.1.1 β (by linarith)).1,
      ((h8 i hi2 n hn v hnv).2.1.2 β (by linarith)).2.2⟩ :
      ‖(S i).chiM n β v‖ ≤ C₈ / n ^ 2 ∧ (S i).F v ((S i).ch n v ((S i).xout n β v))
        = (S i).ch (n - 1) v ((S i).xout (n - 1) (β + (S i).chiM n β v) v))
  -- Step 2, incoming
  obtain ⟨βm, hβm, hPm⟩ := incoming hC₈ hTP (j := j) (m := m) (by omega) (by omega)
    (by linarith) m3 (β := β) (by nlinarith) (m - j) (by omega)
  have hjm2 : j + (m - j) = m := by omega
  rw [hjm2] at hβm hPm
  have hβm' : ‖βm - β‖ ≤ 2 * C₈ / j := by
    refine hβm.trans ?_
    have h1 : 1 / ((j : ℝ) - 1) ≤ 2 / j := by
      rw [div_le_div_iff₀ (by linarith) hjpos]; linarith
    have h2 : 0 ≤ 1 / ((m : ℝ) - 1) := by
      have : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
      positivity
    calc _ ≤ C₈ * (2 / j) := mul_le_mul_of_nonneg_left (by linarith) hC₈.le
      _ = _ := by ring
  have hEm := (hest i hi3 m (by omega) v (by linarith)).2
  have hinv : ∀ {a : ℝ}, 0 < a → ∀ {x : ℝ}, (l : ℝ) ≤ x → a / x ≤ a / l := fun ha x hx =>
    div_le_div_of_nonneg_left ha.le hlpos hx
  have h2C : 2 * C₈ / j ≤ κ * m := by
    rw [div_le_iff₀ hjpos]
    have : κ * l ≤ κ * m := mul_le_mul_of_nonneg_left (by linarith) hκ.le
    have h3 : 0 < κ * m := by positivity
    nlinarith
  have hβmn : ‖βm‖ ≤ 2 * κ * m := by
    have h1 := norm_le_norm_add_norm_sub' βm β
    have h2 : c₂ * j ≤ κ * m := mul_le_mul hc3 hjm' hjpos.le hκ.le
    linarith
  have hβm100 : ‖βm‖ < m / 100 := by
    have h1 := norm_le_norm_add_norm_sub' βm β
    have h2 : 2 * C₈ / j ≤ 1 := by rw [div_le_iff₀ hjpos]; linarith
    have h3 : 2 * C₈ / j ≤ m / 800 := by rw [div_le_iff₀ hjpos]; nlinarith
    have h4 : c₂ * j ≤ 1 / 800 * m := mul_le_mul hc1 hjm' hjpos.le (by norm_num)
    linarith
  obtain ⟨hx1, hx2⟩ := hEm.xin_spec hmpos (by linarith) hβm100
  set x₀ := (S i).xin m βm v with hx₀
  have hx₀n : ‖x₀‖ ≤ κ := by
    have h1 := (hEm.Ax_lips hmpos (by linarith) (ball_subset_ball (by norm_num) hx1)
      (mem_ball_self (by norm_num) : (0 : ℂ) ∈ ball 0 (1 / 50))).1
    rw [hx2, Est.Ax_zero, sub_zero, sub_zero] at h1
    have h2 : π * m * ‖x₀‖ ≤ π * m * κ := by
      refine (h1.trans hβmn).trans ?_
      have : 0 < κ * m := by positivity
      nlinarith [Real.pi_gt_three]
    exact le_of_mul_le_mul_left h2 (by positivity)
  -- the middle
  obtain ⟨y, hy, hFy, hby⟩ := hmid' x₀ hx₀n
  rw [hx2] at hby
  set b := (S i).bx m v y with hb
  have hql : C₉ / q ≤ C₉ / l := hinv hC₉ (by linarith)
  have hjl : 2 * C₈ / j ≤ 2 * C₈ / l := hinv (by positivity) hlj'
  have hbτ : ‖b - (τ - β)‖ ≤ (C₉ + 2 * C₈) / l := by
    have e : b - (τ - β) = (b - (τ - βm)) - (βm - β) := by ring
    rw [e]
    calc _ ≤ C₉ / l + 2 * C₈ / l := (norm_sub_le _ _).trans (add_le_add (hby.trans hql) (hβm'.trans hjl))
      _ = _ := by ring
  have hCl : (C₉ + 3 * C₈) / l ≤ l / 1600 := by
    rw [div_le_iff₀ hlpos]; nlinarith
  have hCl' : (C₉ + 2 * C₈) / l ≤ l / 1600 :=
    (div_le_div_of_nonneg_right (by linarith) hlpos.le).trans hCl
  have hbn : ‖b‖ ≤ l / 400 := by
    have h1 := norm_le_norm_add_norm_sub' b (τ - β)
    have h2 : c₂ * l ≤ 1 / 800 * l := mul_le_mul_of_nonneg_right hc1 hlpos.le
    linarith
  have hyb : y = (S i).xout m b v := hEm.eq_xout hmpos (by linarith)
    (ball_subset_ball (by norm_num) hy) (by rw [← hb]; linarith)
  -- Step 3, outgoing
  obtain ⟨b', hb', hPl⟩ := outgoing hC₈ hTM (l := l) (m := m) (by omega) hl6 (by linarith) m3
    hbn (m - l) (by omega)
  have hml : m - (m - l) = l := by omega
  rw [hml, ← hyb] at hPl
  rw [hml] at hb'
  have hb'τ : ‖b' - (τ - β)‖ ≤ (C₉ + 3 * C₈) / l := by
    have h1 : C₈ * (1 / (l : ℝ) - 1 / m) ≤ C₈ / l := by
      have : 0 < C₈ * (1 / (m : ℝ)) := by positivity
      rw [mul_sub, mul_one_div]; linarith
    have e : b' - (τ - β) = (b' - b) + (b - (τ - β)) := by ring
    rw [e]
    calc _ ≤ C₈ / l + (C₉ + 2 * C₈) / l := (norm_add_le _ _).trans (add_le_add (hb'.trans h1) hbτ)
      _ = _ := by ring
  have hEl := (hest i hi3 l (by omega) v ((hsmall l (by omega)).trans (by linarith))).2
  have hb'n : ‖b'‖ < l / 100 := by
    have h1 := norm_le_norm_add_norm_sub' b' (τ - β)
    have h2 : c₂ * l ≤ 1 / 800 * l := mul_le_mul_of_nonneg_right hc1 hlpos.le
    linarith
  obtain ⟨hz1, hz2⟩ := hEl.xout_spec hlpos ((hsmall l (by omega)).trans (by linarith)) hb'n
  refine ⟨_, hz1, ?_, by rw [hz2]; exact hb'τ⟩
  have e : q - j - l = (m - l) + ((q - 2 * m) + (m - j)) := by omega
  rw [e, Function.iterate_add_apply, Function.iterate_add_apply, hPm, hFy, hPl]

/-- **Proposition 16.9** of [Jas26b] (a passage), with `c'_ω = 1/100`.

There are constants `c₂ ∈ (0, c'_ω/4]`, `C`, `l₀`, `k₀` such that, for `k ≥ k₀`, integers
`l₀ ≤ l ≤ j ≤ c₂ q` and `T = 2πi/v = q + τ` with `|τ| ≤ c₂ j`:
* (a) if `|β| ≤ c₂ j` and `|τ - β| ≤ c₂ l`, and `P = u_j + e_j x` is the point with `A_j(P) = β` given by
  Lemma 16.7(c), then `F^{q-j-l}(P)` lies within `1/200` of the position `-1/2` in the chart at the turn
  `l`, and `b_l(F^{q-j-l}(P)) = τ - β + O(1/l)`.
* (b) if `|τ| ≤ c₂ j/4` and `|b| ≤ c₂ l/4`, the equation `b_l(F^{q-j-l}(P)) = b` has exactly one solution
  `β` with `|β - τ| ≤ c₂ l/2`, and `β = τ - b + O(1/l)`.

The constants depend on the family `S` of components only, that is, they are absolute when `S` is the
family of all components. The rate `O(1/l)` is a true rate: the `o(1)` terms of the hypotheses enter only
through cutoffs. -/
theorem prop_16_9 : ∃ c₂ C : ℝ, ∃ l₀ k₀ : ℕ, 0 < c₂ ∧ c₂ ≤ 1 / 100 / 4 ∧ 0 < C ∧
    ∀ i, k₀ ≤ (S i).k → ∀ q j l : ℕ, l₀ ≤ l → l ≤ j → (j : ℝ) ≤ c₂ * q → ∀ v τ : ℂ,
      2 * π * I / v = q + τ → ‖τ‖ ≤ c₂ * j →
      -- (a)
      (∀ β : ℂ, ‖β‖ ≤ c₂ * j → ‖τ - β‖ ≤ c₂ * l →
        ∃! x, (x ∈ ball (0 : ℂ) (1 / 200) ∧ (S i).A j v ((S i).ch j v x) = β) ∧
          (∃ y ∈ ball (-1 / 2 : ℂ) (1 / 200),
            ((S i).F v)^[q - j - l] ((S i).ch j v x) = (S i).ch l v y) ∧
          ‖(S i).b l v (((S i).F v)^[q - j - l] ((S i).ch j v x)) - (τ - β)‖ ≤ C / l) ∧
      -- (b)
      (‖τ‖ ≤ c₂ * j / 4 → ∀ b : ℂ, ‖b‖ ≤ c₂ * l / 4 →
        (∃! β, ‖β - τ‖ ≤ c₂ * l / 2 ∧
          (S i).b l v (((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v))) = b) ∧
        ∀ β : ℂ, ‖β - τ‖ ≤ c₂ * l / 2 →
          (S i).b l v (((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v))) = b →
          ‖β - (τ - b)‖ ≤ C / l) := by
  obtain ⟨c₂, C, l₀, k₀, hc0, hc1, hC, h⟩ := passage_a H
  have hcw := cw_pos
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (16 * C / c₂)
  refine ⟨c₂, C, max l₀ n₁, k₀, hc0, hc1, hC, fun i hi q j l hl hlj hjq v τ hv hτ => ?_⟩
  simp only [max_le_iff] at hl
  obtain ⟨hl1, hE, ha⟩ := h i hi q j l hl.1 hlj hjq v τ hv hτ
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hlpos : (0 : ℝ) < l := by linarith
  have hlj' : (l : ℝ) ≤ j := by exact_mod_cast hlj
  have hjpos : (0 : ℝ) < j := by linarith
  have hlC : 16 * C ≤ c₂ * l := by
    have h1 : 16 * C / c₂ < l := hn₁.trans_le (by exact_mod_cast hl.2)
    rw [div_lt_iff₀ hc0] at h1; linarith
  obtain ⟨hjv, hEj⟩ := hE j (Or.inl rfl)
  obtain ⟨hlv, hEl⟩ := hE l (Or.inr rfl)
  obtain ⟨hvr, Ej⟩ := hEj v (by linarith)
  have El := (hEl v (by linarith)).2
  have hβj : ∀ β : ℂ, ‖β‖ ≤ c₂ * j → ‖β‖ < j / 100 := fun β hβ => by nlinarith
  constructor
  · intro β hβ hβτ
    obtain ⟨hx1, hx2⟩ := Ej.xin_spec hjpos (by linarith) (hβj β hβ)
    obtain ⟨y, hy, hy1, hy2⟩ := ha β hβ hβτ
    refine ⟨(S i).xin j β v, ⟨⟨hx1, hx2⟩, ⟨y, hy, hy1⟩, by rw [hy1]; exact hy2⟩, ?_⟩
    rintro x ⟨⟨h1, h2⟩, -⟩
    exact Ej.Ax_inj hjpos (by linarith) (ball_subset_ball (by norm_num) h1)
      (ball_subset_ball (by norm_num) hx1) (h2.trans hx2.symm)
  · intro hτ4 b hb
    set f : ℂ → ℂ := fun β =>
      (S i).b l v (((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v))) with hf
    have hcl : 0 < c₂ * l := by positivity
    have hclj : c₂ * l ≤ c₂ * j := mul_le_mul_of_nonneg_left hlj' hc0.le
    have hrange : ∀ β : ℂ, ‖β - τ‖ < 3 * (c₂ * l) / 4 → ‖β‖ ≤ c₂ * j ∧ ‖τ - β‖ ≤ c₂ * l := by
      intro β hβ
      have h1 := norm_le_norm_add_norm_sub' β τ
      exact ⟨by linarith, by rw [norm_sub_rev]; linarith⟩
    -- the error term
    set Ψ : ℂ → ℂ := fun β => f β - (τ - β) with hΨ
    have hΨb : ∀ β ∈ ball τ (3 * (c₂ * l) / 4), ‖Ψ β‖ ≤ C / l := by
      intro β hβ
      rw [mem_ball, dist_eq_norm] at hβ
      obtain ⟨h1, h2⟩ := hrange β hβ
      obtain ⟨y, hy, hy1, hy2⟩ := ha β h1 h2
      simp only [hΨ, hf]
      rw [hy1]; exact hy2
    have hΨd : DifferentiableOn ℂ Ψ (ball τ (3 * (c₂ * l) / 4)) := by
      intro β hβ
      rw [mem_ball, dist_eq_norm] at hβ
      obtain ⟨h1, h2⟩ := hrange β hβ
      obtain ⟨y, hy, hy1, hy2⟩ := ha β h1 h2
      have d1 : DifferentiableAt ℂ (fun β => (S i).xin j β v) β := by
        have h4 : DifferentiableAt ℂ (fun w : ℂ => (w, v)) β := by fun_prop
        exact DifferentiableAt.comp (g := fun p : ℂ × ℂ => (S i).xin j p.1 p.2) (f := fun w => (w, v)) β
          (xin_diff H i hjpos hEj (by linarith) (hβj β h1)) h4
      have d2 : DifferentiableAt ℂ (fun β => (S i).ch j v ((S i).xin j β v)) β :=
        DifferentiableAt.comp (g := (S i).ch j v) β ((S i).ch_deriv j v _).differentiableAt d1
      have d3 : DifferentiableAt ℂ
          (fun β => ((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v))) β :=
        DifferentiableAt.comp (g := ((S i).F v)^[q - j - l]) β
          ((F_diff H i hvr).iterate (q - j - l) _) d2
      have hmem : ((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v)) ∈ (S i).ch l v '' Nn := by
        rw [hy1]; exact mem_image_of_mem _ (ball_half_sub (ball_subset_ball (by norm_num) hy))
      obtain ⟨Φ, hΦ, hΦ'⟩ := El.exists_prim
      have d4 : DifferentiableAt ℂ ((S i).b l v)
          (((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v))) := by
        have h5 : DifferentiableAt ℂ (fun z => -(Φ z - Φ ((S i).u l v)) - 2 * (l : ℂ))
            (((S i).F v)^[q - j - l] ((S i).ch j v ((S i).xin j β v))) :=
          (((hΦ _ hmem).differentiableAt.sub_const _).neg).sub_const _
        refine h5.congr_of_eventuallyEq ?_
        filter_upwards [El.image_open.mem_nhds hmem] with z hz
        rw [Comp.b, Comp.A, hΦ' _ Est.u_mem _ hz]
      have d5 : DifferentiableAt ℂ f β := DifferentiableAt.comp (g := (S i).b l v) β d4 d3
      exact (d5.sub (by fun_prop)).differentiableWithinAt
    -- `f` is close to `β ↦ -β`
    have hinc : ∀ a ∈ closedBall τ (c₂ * l / 2), ∀ a' ∈ closedBall τ (c₂ * l / 2),
        ‖f a - f a' - (-1) * (a - a')‖ ≤ ‖(-1 : ℂ)‖ / 2 * ‖a - a'‖ := by
      intro a ha a' ha'
      have hsub : ∀ z ∈ closedBall τ (c₂ * l / 2),
          closedBall z (c₂ * l / 8) ⊆ ball τ (3 * (c₂ * l) / 4) := fun z hz =>
        closedBall_subset_ball' (by rw [mem_closedBall] at hz; linarith)
      have h1 := incr (f := Ψ) (f' := deriv Ψ) (m := 0) (κ := 1 / 2)
        (convex_closedBall τ (c₂ * l / 2)) (fun z hz => (hΨd.differentiableAt (isOpen_ball.mem_nhds
          (hsub z hz (mem_closedBall_self (by positivity))))).hasDerivAt) (fun z hz => by
          rw [sub_zero]
          refine (cauchy isOpen_ball hΨd (by positivity) (hsub z hz)
            (fun w hw => hΨb w (hsub z hz hw))).trans ?_
          rw [div_div, div_le_iff₀ (by positivity)]
          nlinarith) ha ha'
      have e : f a - f a' - (-1) * (a - a') = Ψ a - Ψ a' - 0 * (a - a') := by
        simp only [hΨ]; ring
      rw [e, norm_neg, norm_one]; exact h1
    have hCl : C / l ≤ c₂ * l / 16 := by
      rw [div_le_iff₀ hlpos]; nlinarith
    have hsub : closedBall (τ - b) (2 * (C / l)) ⊆ closedBall τ (c₂ * l / 2) :=
      closedBall_subset_closedBall' (by
        rw [dist_eq_norm, show τ - b - τ = -b by ring, norm_neg]; linarith)
    have hin : ∀ β : ℂ, ‖β - τ‖ ≤ c₂ * l / 2 → β ∈ ball τ (3 * (c₂ * l) / 4) := fun β hβ => by
      rw [mem_ball, dist_eq_norm]; linarith
    obtain ⟨β, hβ, hfβ⟩ := solve (f := f) (c := τ - b) (m := -1) (β := b) (r := 2 * (C / l))
      (by positivity) (by norm_num) (fun x hx y hy => hinc x (hsub hx) y (hsub hy)) (by
        have h1 := hΨb (τ - b) (hin _ (by rw [show τ - b - τ = -b by ring, norm_neg]; linarith))
        have e : f (τ - b) - b = Ψ (τ - b) := by simp only [hΨ]; ring
        rw [e, norm_neg, norm_one]; linarith)
    refine ⟨⟨β, ⟨by simpa [dist_eq_norm] using hsub hβ, hfβ⟩, ?_⟩, ?_⟩
    · rintro β' ⟨h1, h2⟩
      have h3 := (lips (hinc β' (by simpa [dist_eq_norm] using h1) β (hsub hβ))).1
      change f β' = b at h2
      rw [h2, hfβ, sub_self, norm_zero, norm_neg, norm_one] at h3
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
    · intro β' h1 h2
      change f β' = b at h2
      have h3 := hΨb β' (hin β' h1)
      have e : β' - (τ - b) = Ψ β' := by simp only [hΨ]; rw [h2]; ring
      rw [e]; exact h3

end

/-! ## The hypotheses are satisfiable

The family `F_v(z) = z - (e^{2πiz} + e^v - 1)/(2πi)` with critical point `0`, `z_h = 1` and fixed points
`w_0 = -X(v)`, `w_h = w_0 + 1` has `V_0 = V` exactly, and all the fields of `PassageHyp` hold for it,
including (16.1). So the theorems above are not vacuous. -/

end GeneralMultibrot.Passage
