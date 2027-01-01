module

public import GeneralMultibrot.Base
public import GeneralMultibrot.RigidityQuantitative
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unicritical affine normalization, actual returns, and parameter deformations

The polynomial statements here concern arbitrary complex polynomials and prove
that the assumed critical multiplicity really forces the normalized unicritical
form. They are not axioms concerning existence of a quasiconformal deformation.
-/

open Polynomial Set
open scoped BigOperators

namespace GeneralMultibrot.UnicriticalNormalization

open GeneralMultibrot.RigidityQuantitative

/-- If a monic degree-d polynomial has derivative root of order d−1 at a,
its derivative is exactly d times (X−a)^(d−1). -/
theorem derivative_normal_form (P : ℂ[X]) (d : ℕ) (a : ℂ)
    (hmonic : P.Monic) (hdeg : P.natDegree = d)
    (hmult : rootMultiplicity a P.derivative = d - 1) :
    P.derivative = C (d : ℂ) * (X - C a) ^ (d-1) := by
  have hdiv : (X - C a) ^ (d-1) ∣ P.derivative := by
    have h := pow_rootMultiplicity_dvd P.derivative a
    rwa [hmult] at h
  have hmon : ((X-C a)^(d-1)).Monic := (monic_X_sub_C a).pow _
  have hdeg' : P.derivative.natDegree ≤ ((X-C a)^(d-1)).natDegree := by
    rw [natDegree_derivative, hdeg, (monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C, mul_one]
  calc
    P.derivative = C P.derivative.leadingCoeff * (X-C a)^(d-1) :=
      eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hmon hdiv hdeg'
    _ = _ := by simp [leadingCoeff_derivative, hmonic.leadingCoeff, hdeg]

/-- Critical multiplicity d−1 forces the exact shifted power plus constant. -/
theorem shifted_normal_form (P : ℂ[X]) (d : ℕ) (a : ℂ) (hd : 1 ≤ d)
    (hmonic : P.Monic) (hdeg : P.natDegree = d)
    (hmult : rootMultiplicity a P.derivative = d - 1) :
    P = (X-C a)^d + C (P.eval a) := by
  have hder := derivative_normal_form P d a hmonic hdeg hmult
  have hzero : derivative (P - (X-C a)^d) = 0 := by
    rw [derivative_sub, hder, derivative_pow, derivative_X_sub_C, mul_one, sub_self]
  have hconst := eq_C_of_derivative_eq_zero hzero
  have heval := congrArg (fun q : ℂ[X] ↦ q.eval a) hconst
  simp only [eval_sub, eval_pow, eval_X, eval_C, sub_self, zero_pow (Nat.ne_of_gt hd), sub_zero] at heval
  calc
    P = (X-C a)^d + (P - (X-C a)^d) := by ring
    _ = (X-C a)^d + C (P.eval a) := by rw [hconst, ← heval]

/-- Over the complex numbers, having only one derivative root is itself
sufficient to establish its full multiplicity. -/
theorem derivative_rootMultiplicity_of_sole_root (P : ℂ[X]) (d : ℕ) (a : ℂ)
    (hdeg : P.natDegree = d)
    (hsole : ∀ z : ℂ, P.derivative.eval z = 0 → z = a) :
    rootMultiplicity a P.derivative = d - 1 := by
  classical
  have hroots : P.derivative.roots = Multiset.replicate P.derivative.roots.card a := by
    apply Multiset.eq_replicate_card.mpr
    intro z hz
    exact hsole z (isRoot_of_mem_roots hz)
  have hn : P.derivative.roots.card = d-1 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_derivative, hdeg]
  rw [← count_roots, hroots, Multiset.count_replicate_self, hn]

/-- In the normalized critical coordinate 0 there is no additional parameter:
monic, degree d, sole critical point 0 implies `P = X^d + C(P(0))`. -/
theorem monic_sole_critical_zero (P : ℂ[X]) (d : ℕ) (hd : 2 ≤ d)
    (hmonic : P.Monic) (hdeg : P.natDegree = d)
    (hsole : ∀ z : ℂ, P.derivative.eval z = 0 → z = 0) :
    P = X^d + C (P.eval 0) := by
  have hmult := derivative_rootMultiplicity_of_sole_root P d 0 hdeg hsole
  simpa using shifted_normal_form P d 0 (by omega) hmonic hdeg hmult

/-- Converse: a polynomial `z^d+c` has unique critical point 0 with order
exactly d−1, is monic, and has degree d. -/
theorem centered_power_converse (d : ℕ) (hd : 2 ≤ d) (c : ℂ) :
    (X^d + C c : ℂ[X]).Monic ∧
    (X^d+C c : ℂ[X]).natDegree=d ∧
    (∀ z : ℂ, (derivative (X^d+C c : ℂ[X])).eval z = 0 ↔ z=0) ∧
    rootMultiplicity 0 (derivative (X^d+C c : ℂ[X]))=d-1 := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hm : d-1 ≠ 0 := by omega
  refine ⟨monic_X_pow_add_C c (by omega), natDegree_X_pow_add_C, ?_, ?_⟩
  · intro z
    rw [derivative_add, derivative_C, add_zero, derivative_X_pow, eval_C_mul, eval_pow, eval_X]
    simp [hd0, hm]
  · rw [derivative_add, derivative_C, add_zero, derivative_X_pow, rootMultiplicity_C_mul hd0]
    simpa using rootMultiplicity_X_sub_C_pow (0 : ℂ) (d-1)

/-- Translation of the sole critical point to 0 gives the standard unicritical
normalization; the parameter is its original critical value minus a. -/
theorem translated_critical_form (P : ℂ[X]) (d : ℕ) (a : ℂ) (hd : 2 ≤ d)
    (hmonic : P.Monic) (hdeg : P.natDegree = d)
    (hsole : ∀ z : ℂ, P.derivative.eval z = 0 → z = a) :
    P.comp (X+C a) - C a = X^d + C (P.eval a - a) := by
  have hmult := derivative_rootMultiplicity_of_sole_root P d a hdeg hsole
  rw [shifted_normal_form P d a (by omega) hmonic hdeg hmult, add_comp, pow_comp, sub_comp,
    X_comp, C_comp, C_comp, C_sub, add_sub_cancel_right]
  simp [zero_pow (by omega : d ≠ 0)]
  ring

/-- The polynomial for a single actual iterate. -/
noncomputable def iterationPolynomial (d : ℕ) (c : ℂ) : ℂ[X] := X^d+C c

/-- Composition with the one-step polynomial is exactly the existing n+1 return. -/
theorem returnPolynomial_succ_comp (d n : ℕ) (c : ℂ) :
    returnPolynomial d c (n+1) = (iterationPolynomial d c).comp (returnPolynomial d c n) := by
  simp [iterationPolynomial, returnPolynomial, add_comp, pow_comp, X_comp, C_comp]

/-- The chain rule along the actual orbit: the full derivative of the n-fold
return is the product of the n one-step derivatives. -/
theorem returnPolynomial_derivative_product (d n : ℕ) (c z : ℂ) :
    (derivative (returnPolynomial d c n)).eval z =
      ∏ j ∈ Finset.range n, (d : ℂ) * ((criticalIter d c)^[j] z)^(d-1) := by
  induction n with
  | zero => simp [returnPolynomial]
  | succ n ih =>
      rw [returnPolynomial_succ_comp, derivative_comp, eval_mul, eval_comp, ih,
        Finset.prod_range_succ]
      simp only [iterationPolynomial, derivative_add, derivative_C, add_zero, derivative_X_pow,
        eval_C_mul, eval_pow, eval_X, eval_returnPolynomial_iterate]
      rfl

/-- The actual affinely rescaled p-return, polynomial in its dynamical variable. -/
noncomputable def normalizedReturnPoly (d p : ℕ) (c A : ℂ) : ℂ[X] :=
    C A * (returnPolynomial d c p).comp (C A⁻¹*X)

/-- The normalized return evaluates to `A f_c^p(z/A)` exactly. -/
theorem eval_normalizedReturnPoly (d p : ℕ) (c A z : ℂ) :
    (normalizedReturnPoly d p c A).eval z = A * (criticalIter d c)^[p] (A⁻¹*z) := by
  simp only [normalizedReturnPoly, eval_C_mul, eval_comp, eval_X, eval_returnPolynomial_iterate]
  rfl

/-- Its constant term is exactly the scaled critical orbit value. -/
theorem coeff_zero_normalizedReturnPoly (d p : ℕ) (c A : ℂ) :
    (normalizedReturnPoly d p c A).coeff 0 = A * criticalOrbit d c p := by
  rw [coeff_zero_eq_eval_zero, eval_normalizedReturnPoly, mul_zero]
  rfl

/-- The scale determined by the actual previous critical orbit product
normalizes the order-d coefficient of the p-return to 1. -/
theorem coeff_d_normalizedReturnPoly (d p : ℕ) (hd : 2 ≤ d) (c A : ℂ) (hA : A ≠ 0)
    (hscale : A^(d-1) = (returnPolynomial d c p).coeff d) :
    (normalizedReturnPoly d p c A).coeff d = 1 :=
  normalizedReturn_coeff d (by omega) (returnPolynomial d c p) A hA hscale.symm

/-- Boundary rigidity of an analytic parameter deformation into the actual
Multibrot set. The complex deformation and its bounded-orbit property are
hypotheses; no MLC or rigidity assumption enters the argument. -/
theorem multibrot_boundary_analytic_deformation_constant (d : ℕ) {U : Set ℂ} {g : ℂ → ℂ} {a : ℂ}
    (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U) (ho : IsOpen U)
    (hm : MapsTo g U (multibrotSet d)) (ha : a ∈ U)
    (hb : g a ∈ frontier (multibrotSet d)) : ∀ b ∈ U, g b = g a :=
  analyticDeformation_constant hg hU ho hm ha hb.2

end GeneralMultibrot.UnicriticalNormalization
