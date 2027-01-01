module

public import GeneralMultibrot.Base
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! # Simplicity of all critical-orbit centers in every degree.

This extends Gleason's mod-two argument to arbitrary degree. The proof over
characteristic zero uses an integral element evaluated at the same center:
`P'_n = 1 + d B`, so vanishing would force the integral element `B(a)` to
be the nonintegral rational `-1/d`. The reduction identity is also recorded.
No reduction of a complex root modulo a prime is presumed.
-/

open Polynomial
open scoped Polynomial

namespace GeneralMultibrot.CenterTransversality

/-- The actual critical-orbit polynomial in the parameter variable. -/
noncomputable def parameterPolynomial (R : Type*) [CommRing R] (d : ℕ) : ℕ → R[X]
  | 0 => 0
  | n + 1 => parameterPolynomial R d n ^ d + X

@[simp] theorem parameterPolynomial_zero (R : Type*) [CommRing R] (d : ℕ) :
    parameterPolynomial R d 0 = 0 := rfl

theorem parameterPolynomial_succ (R : Type*) [CommRing R] (d n : ℕ) :
    parameterPolynomial R d (n + 1) = parameterPolynomial R d n ^ d + X := rfl

@[simp] theorem parameterPolynomial_one (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d) :
    parameterPolynomial R d 1 = X := by
  simp [parameterPolynomial, zero_pow hd.ne']

theorem map_parameterPolynomial {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d n : ℕ) :
    (parameterPolynomial R d n).map f = parameterPolynomial S d n := by
  induction n with
  | zero => simp
  | succ n ih => simp [parameterPolynomial_succ, ih]

theorem monic_natDegree_parameterPolynomial (R : Type*) [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (parameterPolynomial R d (n + 1)).Monic ∧
      (parameterPolynomial R d (n + 1)).natDegree = d ^ n := by
  have hdpos : 0 < d := by omega
  induction n with
  | zero => simp [parameterPolynomial_one R hdpos]
  | succ n ih =>
      obtain ⟨hm, hdeg⟩ := ih
      have hpow : (parameterPolynomial R d (n + 1) ^ d).natDegree = d * d ^ n := by
        rw [hm.natDegree_pow, hdeg]
      have hlt : (X : R[X]).natDegree < (parameterPolynomial R d (n + 1) ^ d).natDegree := by
        rw [natDegree_X, hpow]
        have hpos : 0 < d ^ n := pow_pos hdpos _
        nlinarith
      rw [parameterPolynomial_succ]
      refine ⟨(hm.pow d).add_of_left (degree_lt_degree hlt), ?_⟩
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, hpow, pow_succ, mul_comm]

theorem eval_parameterPolynomial (d n : ℕ) (a : ℂ) :
    (parameterPolynomial ℂ d n).eval a = criticalOrbit d a n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [parameterPolynomial_succ, eval_add, eval_pow, eval_X, ih, criticalOrbit_succ]

/-- Exact derivative recurrence displays the factor d before reduction. -/
theorem derivative_parameterPolynomial_succ (R : Type*) [CommRing R] (d n : ℕ) :
    (parameterPolynomial R d (n + 1)).derivative =
      C (d : R) * (parameterPolynomial R d n ^ (d - 1) *
        (parameterPolynomial R d n).derivative) + 1 := by
  rw [parameterPolynomial_succ, derivative_add, derivative_pow, derivative_X, mul_assoc]

/-- The derivative is exactly 1 in every residue ring whose modulus divides d. -/
theorem derivative_reduction_of_dvd {m d : ℕ} (hm : m ∣ d) (n : ℕ) :
    ((parameterPolynomial ℤ d (n + 1)).derivative.map (Int.castRingHom (ZMod m))) = 1 := by
  rw [← derivative_map, map_parameterPolynomial, derivative_parameterPolynomial_succ]
  have hzero : (d : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff d m).2 hm
  simp [hzero]

/-- A root of the actual center polynomial is integral over the integers. -/
theorem isIntegral_center {d n : ℕ} (hd : 2 ≤ d) (a : ℂ)
    (ha : criticalOrbit d a (n + 1) = 0) : IsIntegral ℤ a := by
  refine ⟨parameterPolynomial ℤ d (n + 1),
    (monic_natDegree_parameterPolynomial ℤ hd n).1, ?_⟩
  rw [eval₂_eq_eval_map, map_parameterPolynomial, eval_parameterPolynomial, ha]

/-- Polynomial evaluation with integer coefficients preserves integrality. -/
theorem isIntegral_eval_int (a : ℂ) (ha : IsIntegral ℤ a) (p : ℤ[X]) :
    IsIntegral ℤ ((p.map (Int.castRingHom ℂ)).eval a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.map_add, eval_add] using hp.add hq
  | monomial n r =>
      rw [Polynomial.map_monomial, eval_monomial]
      exact (isIntegral_intCast r).mul (ha.pow n)

/-- No integral element of C can be the negative reciprocal of an integer d ≥ 2. -/
theorem integral_not_neg_reciprocal {d : ℕ} (hd : 2 ≤ d) {b : ℂ}
    (hb : IsIntegral ℤ b) : (d : ℂ) * b + 1 ≠ 0 := by
  intro hz
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hdiv : b = -(1 : ℂ) / (d : ℂ) := by
    apply (eq_div_iff hdc).2
    linear_combination hz
  have hrat : b ∈ Set.range (Rat.cast : ℚ → ℂ) := by
    refine ⟨-(1 : ℚ) / (d : ℚ), ?_⟩
    push_cast
    exact hdiv.symm
  obtain ⟨k, hk⟩ := hb.mem_range_ratCast_iff.1 hrat
  change (k : ℂ) = b at hk
  rw [← hk] at hz
  have hzi : (d : ℤ) * k + 1 = 0 := by exact_mod_cast hz
  have hdvd : (d : ℤ) ∣ (1 : ℤ) := ⟨-k, by rw [mul_neg]; omega⟩
  have hunit : IsUnit (d : ℤ) := isUnit_of_dvd_one hdvd
  have hnat : (d : ℤ) = 1 ∨ (d : ℤ) = -1 := Int.isUnit_iff.mp hunit
  omega

/-- Gleason transversality for every complex center, in every degree d ≥ 2. -/
theorem parameterPolynomial_derivative_ne_zero_of_center {d n : ℕ} (hd : 2 ≤ d)
    (a : ℂ) (ha : criticalOrbit d a (n + 1) = 0) :
    (parameterPolynomial ℂ d (n + 1)).derivative.eval a ≠ 0 := by
  have hint := isIntegral_center hd a ha
  let B : ℤ[X] := parameterPolynomial ℤ d n ^ (d - 1) *
    (parameterPolynomial ℤ d n).derivative
  have hB := isIntegral_eval_int a hint B
  rw [derivative_parameterPolynomial_succ, eval_add, eval_mul, eval_C, eval_one]
  have hmap : (B.map (Int.castRingHom ℂ)) = parameterPolynomial ℂ d n ^ (d - 1) *
        (parameterPolynomial ℂ d n).derivative := by
    simp [B, ← derivative_map, map_parameterPolynomial]
  rw [← hmap]
  exact integral_not_neg_reciprocal hd hB

/-- Actual parameter derivative of the holomorphic critical orbit does not vanish at a center. -/
theorem deriv_criticalOrbit_ne_zero_of_center {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (a : ℂ) (ha : criticalOrbit d a n = 0) :
    deriv (fun c : ℂ => criticalOrbit d c n) a ≠ 0 := by
  have heq : (fun c : ℂ => criticalOrbit d c n) =
      (fun c : ℂ => (parameterPolynomial ℂ d n).eval c) :=
    funext fun c => (eval_parameterPolynomial d n c).symm
  rw [heq, ((parameterPolynomial ℂ d n).hasDerivAt a).deriv]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact parameterPolynomial_derivative_ne_zero_of_center hd a ha

/-- Each root in the actual center polynomial has multiplicity exactly one. -/
theorem center_rootMultiplicity_eq_one {d n : ℕ} (hd : 2 ≤ d) (a : ℂ)
    (ha : criticalOrbit d a (n + 1) = 0) :
    (parameterPolynomial ℂ d (n + 1)).rootMultiplicity a = 1 := by
  set P := parameterPolynomial ℂ d (n + 1)
  have hmon : P.Monic := (monic_natDegree_parameterPolynomial ℂ hd n).1
  have hr : P.IsRoot a := by
    show (parameterPolynomial ℂ d (n + 1)).eval a = 0
    rw [eval_parameterPolynomial, ha]
  have hder : ¬ P.derivative.IsRoot a := parameterPolynomial_derivative_ne_zero_of_center hd a ha
  have hmul : P.derivative.rootMultiplicity a = 0 := rootMultiplicity_eq_zero hder
  rw [derivative_rootMultiplicity_of_root hr] at hmul
  have hpos := (rootMultiplicity_pos hmon.ne_zero).2 hr
  omega

/-- Exact number of distinct parameters for which the n+1st critical iterate vanishes. -/
theorem distinct_centers_count {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∃ s : Finset ℂ, s.card = d ^ n ∧ ∀ a : ℂ, a ∈ s ↔ criticalOrbit d a (n + 1) = 0 := by
  classical
  set P := parameterPolynomial ℂ d (n + 1)
  obtain ⟨hmon, hdeg⟩ := monic_natDegree_parameterPolynomial ℂ hd n
  have hnodup : P.roots.Nodup := by
    apply Multiset.nodup_iff_count_eq_one.2
    intro a ha
    rw [count_roots]
    have hroot := isRoot_of_mem_roots ha
    have hcrit : criticalOrbit d a (n + 1) = 0 := by
      rw [← eval_parameterPolynomial]
      exact hroot
    exact center_rootMultiplicity_eq_one hd a hcrit
  refine ⟨P.roots.toFinset, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup hnodup, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
    exact hdeg
  · intro a
    rw [Multiset.mem_toFinset, mem_roots hmon.ne_zero, IsRoot.def, eval_parameterPolynomial]

end GeneralMultibrot.CenterTransversality
