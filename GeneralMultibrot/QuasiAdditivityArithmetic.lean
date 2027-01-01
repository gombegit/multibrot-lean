/-
Private general-degree Multibrot quasi-additivity arithmetic.
Source: J. Kahn, M. Lyubich, The Quasi-Additivity Law in conformal
geometry, Ann. Math. 169 (2009), §2.8 Lemma 2.21 and §2.9.
The finite harmonic-series estimate and final trimmed-route inequality
are proved here. The topological/analytic construction of the trimmed
rectangle routes (KL §§2.1–2.7) is not asserted in these statements.
-/
module
public import GeneralMultibrot.BoundedCoverWidth

@[expose] public section

open Finset
open scoped BigOperators

namespace GeneralMultibrot.QuasiAdditivityArithmetic

/-- Harmonic sum of all positive series widths up through index i. -/
noncomputable def harmonicWidth (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  (∑ j ∈ range (i+1), (b j)⁻¹)⁻¹

lemma harmonicWidth_pos {b : ℕ → ℝ} (hb : ∀ i, 0 < b i) (i : ℕ) :
    0 < harmonicWidth b i :=
  inv_pos.mpr (Finset.sum_pos (fun j _ => inv_pos.mpr (hb j)) (by simp))

@[simp] lemma harmonicWidth_zero (b : ℕ → ℝ) : harmonicWidth b 0 = b 0 := by
  simp [harmonicWidth]

lemma harmonicWidth_inv_succ (b : ℕ → ℝ) (i : ℕ) :
    (harmonicWidth b (i+1))⁻¹ = (harmonicWidth b i)⁻¹ + (b (i+1))⁻¹ := by
  simp only [harmonicWidth, inv_inv, sum_range_succ (f := fun j => (b j)⁻¹) (n := i+1)]

lemma harmonicWidth_strict (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) (i : ℕ) :
    harmonicWidth b (i+1) < harmonicWidth b i := by
  apply (inv_lt_inv₀ (harmonicWidth_pos hb i) (harmonicWidth_pos hb (i+1))).mp
  rw [harmonicWidth_inv_succ]
  exact lt_add_of_pos_right _ (inv_pos.mpr (hb (i+1)))

lemma harmonicWidth_step (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) (i : ℕ) :
    b (i+1) = harmonicWidth b (i+1) +
      harmonicWidth b (i+1)^2 / (harmonicWidth b i - harmonicWidth b (i+1)) := by
  have h := harmonicWidth_inv_succ b i
  have h0 := (harmonicWidth_pos hb i).ne'
  have h1 := (harmonicWidth_pos hb (i+1)).ne'
  have h2 := (hb (i+1)).ne'
  have hd := (sub_pos.mpr (harmonicWidth_strict b hb i)).ne'
  field_simp [h0,h1,h2] at h
  field_simp [hd]
  linear_combination h

/-- Actual arithmetic core of KL's quasi-additivity inequality, with all
indices quantified. The estimate is independent of the number of routes. -/
theorem harmonic_sum_square_bound (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) (n : ℕ) :
    (∑ i ∈ range (n+1), harmonicWidth b i)^2 ≤
      (4/3 : ℝ) * b 0 * ∑ i ∈ range (n+1), b i := by
  by_cases hn : n = 0
  · subst n
    simp
    nlinarith [sq_nonneg (b 0)]
  let u := harmonicWidth b
  let s := ∑ i ∈ range n, u (i+1)
  let t := ∑ i ∈ range n, u (i+1)^2 / (u i - u (i+1))
  have h0 : u 0 = b 0 := harmonicWidth_zero b
  have hn0 : 0 < u n := harmonicWidth_pos hb n
  have hd (i : ℕ) : 0 < u i - u (i+1) := sub_pos.mpr (harmonicWidth_strict b hb i)
  have hsum : ∑ i ∈ range n, (u i - u (i+1)) = u 0 - u n := by
    have he := Finset.sum_range_sub u n
    calc
      ∑ i ∈ range n, (u i - u (i+1)) = -(∑ i ∈ range n, (u (i+1)-u i)) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [he]; ring
  have hsumpos : 0 < u 0 - u n := by
    rw [← hsum]
    exact Finset.sum_pos (fun i _ => hd i) (⟨0,mem_range.mpr (Nat.pos_of_ne_zero hn)⟩)
  have ht : s^2 / (u 0 - u n) ≤ t := by
    have h := Finset.sq_sum_div_le_sum_sq_div (range n) (fun i => u (i+1))
      (g := fun i => u i-u (i+1)) (fun i _ => hd i)
    rw [hsum] at h
    exact h
  have ht' : s^2 / b 0 ≤ t := by
    apply le_trans _ ht
    apply div_le_div_of_nonneg_left (sq_nonneg s) hsumpos
    linarith
  have hT : ∑ i ∈ range (n+1), b i = b 0 + s + t := by
    rw [sum_range_succ']
    have he : (∑ i ∈ range n, b (i+1)) = s + t := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => harmonicWidth_step b hb i
    rw [he]
    ring
  have hA : ∑ i ∈ range (n+1), u i = b 0 + s := by
    rw [sum_range_succ',h0]
    ring
  have hB := (div_le_iff₀ (hb 0)).mp ht'
  change (∑ i ∈ range (n+1), u i)^2 ≤ _
  rw [hA,hT]
  nlinarith [sq_nonneg (s-b 0)]

/-- KL Lemma 2.21, as used after grouping actual trimmed rectangles by
their finite route length. Nonnegativity of a is sufficient. -/
theorem series_width_arithmetic (a b : ℕ → ℝ) (hb : ∀ i, 0 < b i)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ harmonicWidth b i) (n : ℕ) :
    (∑ i ∈ range (n+1), a i)^2 ≤ (4/3 : ℝ) * b 0 * ∑ i ∈ range (n+1), b i := by
  apply le_trans _ (harmonic_sum_square_bound b hb n)
  have hs : (∑ i ∈ range (n+1), a i) ≤ ∑ i ∈ range (n+1), harmonicWidth b i :=
    sum_le_sum fun i _ => hab i
  have hn : 0 ≤ ∑ i ∈ range (n+1), a i := sum_nonneg fun i _ => ha i
  gcongr

/-- KL §2.9, final complete nonlinear inequality once the actual trimmed
route widths satisfy the series and disjoint-roof bounds of §§2.6–2.7.
The retained mass threshold 5/6 is sufficient for the advertised factor
2. These are the precise geometric terms remaining to instantiate. -/
theorem qa_of_trimmed_route_widths (a b : ℕ → ℝ) (hb : ∀ i, 0 < b i)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ harmonicWidth b i)
    (n : ℕ) {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hret : (5/6 : ℝ) * Y ≤ ∑ i ∈ range (n+1), a i)
    (hfirst : b 0 ≤ X) (htotal : ∑ i ∈ range (n+1), b i ≤ Z) :
    Y^2 ≤ 2 * X * Z := by
  have hs := series_width_arithmetic a b hb ha hab n
  have hsumpos : 0 ≤ ∑ i ∈ range (n+1), b i :=
    sum_nonneg fun i _ => (hb i).le
  have hret' : ((5/6 : ℝ) * Y)^2 ≤ (∑ i ∈ range (n+1), a i)^2 := by
    gcongr
  have hXZ : (4/3 : ℝ) * b 0 * ∑ i ∈ range (n+1), b i ≤ (4/3 : ℝ) * X * Z := by
    gcongr
  have hh := hret'.trans (hs.trans hXZ)
  nlinarith [mul_nonneg hX (hsumpos.trans htotal)]

/-- Series widths are superadditive under parallel grouping. This is the
grouping step of KL Lemma 2.18: sum the actual trimmed big-rectangle widths
through their matching little-rectangle columns, without an arbitrary
factor depending on the number of routes. -/
theorem group_series_widths {I : Type*} (s : Finset I) (n : ℕ)
    (P : I → ℝ) (Q : I → ℕ → ℝ) (b : ℕ → ℝ)
    (hP : ∀ i ∈ s, 0 ≤ P i)
    (hQ : ∀ i ∈ s, ∀ j < n+1, 0 < Q i j)
    (hb : ∀ j, 0 < b j)
    (hseries : ∀ i ∈ s, P i ≤ harmonicWidth (Q i) n)
    (hcolumn : ∀ j < n+1, (∑ i ∈ s, Q i j) ≤ b j) :
    ∑ i ∈ s, P i ≤ harmonicWidth b n := by
  classical
  let A := ∑ i ∈ s, P i
  have hA : 0 ≤ A := sum_nonneg hP
  by_cases hA0 : A = 0
  · change A ≤ _
    rw [hA0]
    exact (harmonicWidth_pos hb n).le
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hs : s.Nonempty := by
    by_contra h
    have hnil : s = ∅ := not_nonempty_iff_eq_empty.mp h
    exact hA0 (by simp [A,hnil])
  have hB (j : ℕ) (hj : j < n+1) : 0 < ∑ i ∈ s, Q i j :=
    sum_pos (fun i hi => hQ i hi j hj) hs
  have hcol (j : ℕ) (hj : j < n+1) : A^2 / b j ≤ ∑ i ∈ s, (P i)^2 / Q i j := by
    calc
      _ ≤ A^2 / ∑ i ∈ s, Q i j :=
        div_le_div_of_nonneg_left (sq_nonneg _) (hB j hj) (hcolumn j hj)
      _ ≤ _ := sq_sum_div_le_sum_sq_div s P (fun i hi => hQ i hi j hj)
  have hrow (i : I) (hi : i ∈ s) :
      ∑ j ∈ range (n+1), (P i)^2 / Q i j ≤ P i := by
    have hsum : 0 < ∑ j ∈ range (n+1), (Q i j)⁻¹ :=
      sum_pos (fun j hj => inv_pos.mpr (hQ i hi j (mem_range.mp hj))) (by simp)
    have h := hseries i hi
    rw [harmonicWidth] at h
    have hs1 : P i * (∑ j ∈ range (n+1), (Q i j)⁻¹) ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_right h hsum.le
      rwa [inv_mul_cancel₀ hsum.ne'] at hh
    simp only [div_eq_mul_inv,← mul_sum]
    rw [pow_two,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs1 (hP i hi)).trans_eq (mul_one _)
  have H : A^2 * (∑ j ∈ range (n+1), (b j)⁻¹) ≤ A := by
    calc
      _ = ∑ j ∈ range (n+1), A^2 / b j := by simp only [div_eq_mul_inv,mul_sum]
      _ ≤ ∑ j ∈ range (n+1), ∑ i ∈ s, (P i)^2 / Q i j :=
        sum_le_sum fun j hj => hcol j (mem_range.mp hj)
      _ = ∑ i ∈ s, ∑ j ∈ range (n+1), (P i)^2 / Q i j := sum_comm
      _ ≤ _ := sum_le_sum hrow
  have hsum : 0 < ∑ j ∈ range (n+1), (b j)⁻¹ :=
    sum_pos (fun j _ => inv_pos.mpr (hb j)) (by simp)
  change A ≤ harmonicWidth b n
  rw [harmonicWidth, ← one_div]
  apply (le_div_iff₀ hsum).mpr
  refine le_of_mul_le_mul_left ?_ hApos
  simpa only [← mul_assoc, ← pow_two, mul_one] using H

/-- Exact loss of total width from a finite trimmed route family:
KL's geometric constant M is lost once per route, not once per
iteration period. -/
theorem retained_route_mass {I : Type*} (s : Finset I)
    (width retained : I → ℝ) {M Y : ℝ}
    (hY : ∑ i ∈ s, width i = Y)
    (htrim : ∀ i ∈ s, width i - M ≤ retained i)
    (hlarge : 6 * (s.card : ℝ) * M ≤ Y) :
    (5/6 : ℝ) * Y ≤ ∑ i ∈ s, retained i := by
  have h := sum_le_sum htrim
  rw [sum_sub_distrib,hY,sum_const,nsmul_eq_mul] at h
  linarith

end GeneralMultibrot.QuasiAdditivityArithmetic
