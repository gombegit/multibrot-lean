module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Data.Finset.Prod
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Quantitative algebra for primitive Multibrot normalization and rigidity

The results below formalize finite algebraic and analytic consequences. They do
not assert the existence of actual primitive copies, marked return charts, or
quasiconformal conjugacies. Those remain separate mathematical obligations.
-/

namespace GeneralMultibrot.RigidityQuantitative

open Polynomial
open scoped BigOperators

section PolynomialJets

variable {R : Type*} [CommRing R]

/-- Critical orbit values, with `z₀ = 0`. -/
def criticalValue (d : ℕ) (c : R) : ℕ → R
  | 0 => 0
  | n + 1 => criticalValue d c n ^ d + c

/-- Polynomial expression for the n-fold iterate of `z ↦ z^d + c`. -/
noncomputable def returnPolynomial (d : ℕ) (c : R) : ℕ → R[X]
  | 0 => X
  | n + 1 => returnPolynomial d c n ^ d + C c

/-- The coefficient of order d of the (n+1)-fold return, at the critical point. -/
def firstJetCoeff (d : ℕ) (c : R) : ℕ → R
  | 0 => 1
  | n + 1 => (d : R) * criticalValue d c (n + 1) ^ (d - 1) * firstJetCoeff d c n

/-- First-order binomial expansion with an exact quadratic remainder. -/
theorem binomial_first_order (a b : R) (n : ℕ) :
    ∃ q : R, (a + b) ^ n = a ^ n + (n : R) * a ^ (n - 1) * b + b ^ 2 * q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      cases n with
      | zero => exact ⟨0, by simp⟩
      | succ n =>
          refine ⟨q * (a+b) + ((n+1 : ℕ) : R) * a ^ n, ?_⟩
          rw [pow_succ, hq]
          simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
          ring

/-- The critical iterate has no nonconstant terms of order below d, and the
order-d coefficient is exactly the recursively defined jet. -/
theorem returnPolynomial_jet (d : ℕ) (hd : 1 ≤ d) (c : R) (n : ℕ) :
    ∃ q : R[X], returnPolynomial d c (n + 1) =
      C (criticalValue d c (n + 1)) + C (firstJetCoeff d c n) * X ^ d + X ^ (d + 1) * q := by
  induction n with
  | zero => exact ⟨0, by simp [returnPolynomial, criticalValue, firstJetCoeff, zero_pow (Nat.ne_of_gt hd), add_comm]⟩
  | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      let a := C (criticalValue d c (n + 1))
      let b : R[X] := C (firstJetCoeff d c n)
      let v : R[X] := b + X * q
      have hsplit : returnPolynomial d c (n + 1) = a + X ^ d * v := by
        rw [hq]
        dsimp [a, b, v]
        rw [pow_succ X]
        ring
      obtain ⟨s, hs⟩ := binomial_first_order a (X ^ d * v) d
      refine ⟨((d : R[X]) * a ^ (d - 1) * q) + X ^ (d - 1) * v ^ 2 * s, ?_⟩
      rw [returnPolynomial, hsplit, hs]
      simp only [criticalValue, firstJetCoeff, map_add, map_mul, map_pow, map_natCast]
      have ha : a = (C (criticalValue d c n)) ^ d + C c := by
        dsimp [a]
        rw [criticalValue, map_add, map_pow]
      rw [← ha]
      change a ^ d + (d : R[X]) * a ^ (d - 1) * (X ^ d * v) +
        (X ^ d * v)^2 * s + C c =
        a ^ d + C c + ((d : R[X]) * a ^ (d - 1) * b) * X ^ d +
          X ^ (d + 1) * ((d : R[X]) * a ^ (d - 1) * q + X ^ (d - 1) * v^2 * s)
      have hx : (X : R[X]) ^ d = X ^ (d - 1) * X := by
        calc
          (X : R[X]) ^ d = X ^ ((d-1)+1) := by congr 1; omega
          _ = X ^ (d-1) * X := pow_succ _ _
      rw [pow_succ X d, hx]
      dsimp [v]
      ring

/-- Coefficient of order d of the (n+1)-fold iterate. -/
theorem coeff_returnPolynomial (d : ℕ) (hd : 1 ≤ d) (c : R) (n : ℕ) :
    (returnPolynomial d c (n + 1)).coeff d = firstJetCoeff d c n := by
  obtain ⟨q, hq⟩ := returnPolynomial_jet d hd c n
  rw [hq, coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_X_pow_mul']
  simp [coeff_C, Nat.ne_of_gt hd, Nat.not_le.mpr (Nat.lt_succ_self d)]

/-- Closed product formula for the order-d coefficient: n prior noncritical orbit factors. -/
theorem firstJetCoeff_product (d n : ℕ) (c : R) :
    firstJetCoeff d c n = (d : R)^n *
      (∏ j ∈ Finset.range n, criticalValue d c (j+1)) ^ (d - 1) := by
  induction n with
  | zero => simp [firstJetCoeff]
  | succ n ih =>
      rw [firstJetCoeff, ih, Finset.prod_range_succ, mul_pow, pow_succ]
      ring

/-- A choice of the (d−1)st-root scale has exactly the required (d−1)st power. -/
theorem normalizing_factor_power (d : ℕ) (hd : 1 ≤ d) (c s : R) (n : ℕ)
    (hs : s ^ (d - 1) = (d : R)^n) :
    (s * ∏ j ∈ Finset.range n, criticalValue d c (j+1)) ^ (d-1) =
      (returnPolynomial d c (n+1)).coeff d := by
  rw [mul_pow, hs, coeff_returnPolynomial d hd, firstJetCoeff_product]

/-- The recursively constructed return polynomial really is the full iterate. -/
theorem eval_returnPolynomial_iterate (d n : ℕ) (c z : R) :
    (returnPolynomial d c n).eval z = (fun w : R ↦ w^d+c)^[n] z := by
  induction n with
  | zero => simp [returnPolynomial]
  | succ n ih => simp [returnPolynomial, ih, Function.iterate_succ_apply']


/-- Evaluating the actual iterate at 0 gives the critical orbit. -/
theorem eval_returnPolynomial_zero (d n : ℕ) (c : R) :
    (returnPolynomial d c n).eval 0 = criticalValue d c n := by
  induction n with
  | zero => simp [returnPolynomial, criticalValue]
  | succ n ih => simp [returnPolynomial, criticalValue, ih]


end PolynomialJets

section Normalize
variable {F : Type*} [Field F]

/-- The normalization `A · f^p(z/A)` has coefficient 1 at order d, given the
exact coefficient power identity and nonzero A. -/
theorem normalizedReturn_coeff (d : ℕ) (hd : 1 ≤ d) (P : F[X]) (A : F)
    (hA : A ≠ 0) (hcoeff : P.coeff d = A ^ (d-1)) :
    (C A * P.comp (C A⁻¹ * X)).coeff d = 1 := by
  rw [coeff_C_mul, comp_C_mul_X_coeff, hcoeff]
  have hp : A^d = A*A^(d-1) := by
    calc
      A^d = A^((d-1)+1) := by congr 1; omega
      _ = A*A^(d-1) := pow_succ' _ _
  calc
    A * (A ^ (d-1) * A⁻¹ ^ d) = (A*A^(d-1))*A⁻¹ ^ d := by ring
    _ = A^d * A⁻¹ ^ d := by rw [hp]
    _ = (A*A⁻¹)^d := by rw [mul_pow]
    _ = 1 := by simp [hA]

/-- At a central return whose previous critical orbit points are nonzero, a
nonzero complex algebraic normalization scale exists. All of the degree
scaling is explicit; no degree-dependent analytic choice is presumed. -/
theorem exists_normalizing_factor (d n : ℕ) (hd : 2 ≤ d) (c : ℂ)
    (hcritical : ∀ j < n, criticalValue d c (j+1) ≠ 0) :
    ∃ A : ℂ, A ≠ 0 ∧ A^(d-1) = (returnPolynomial d c (n+1)).coeff d := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((d : ℂ)^n) (by omega : 0 < d-1)
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hp : (d : ℂ)^n ≠ 0 := pow_ne_zero _ hd0
  have hs0 : s ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (by omega : d-1 ≠ 0)] at hs
    exact hp hs.symm
  have hprod : (∏ j ∈ Finset.range n, criticalValue d c (j+1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    exact fun j hj ↦ hcritical j (Finset.mem_range.mp hj)
  refine ⟨s * ∏ j ∈ Finset.range n, criticalValue d c (j+1), mul_ne_zero hs0 hprod, ?_⟩
  exact normalizing_factor_power d (by omega) c s n hs


end Normalize


section CenterDerivative

open Filter
open scoped Topology

/-- At the primitive center, the continuation of the fixed point of the
normalized return has the same derivative as the constant coefficient B. The
order-2d remainder is an explicit hypothesis, not a big-O assumption. -/
theorem fixed_point_center_deriv (d : ℕ) (hd : 2 ≤ d)
    {a zDerivative bDerivative qDerivative : ℂ} {Z B Q : ℂ → ℂ}
    (hZ0 : Z a = 0) (hz : HasDerivAt Z zDerivative a)
    (hb : HasDerivAt B bDerivative a) (hq : HasDerivAt Q qDerivative a)
    (hfix : Z =ᶠ[𝓝 a] fun c ↦ B c + (Z c)^d + (Z c)^(2*d)*Q c) :
    zDerivative = bDerivative := by
  have hp : HasDerivAt (fun c ↦ (Z c)^d) 0 a := by
    convert hz.fun_pow d using 1
    simp [hZ0, zero_pow (by omega : d - 1 ≠ 0)]
  have hpp : HasDerivAt (fun c ↦ (Z c)^(2*d)) 0 a := by
    convert hz.fun_pow (2*d) using 1
    simp [hZ0, zero_pow (by omega : 2*d - 1 ≠ 0)]
  have hr : HasDerivAt (fun c ↦ (Z c)^(2*d)*Q c) 0 a := by
    convert hpp.mul hq using 1
    simp [hZ0, zero_pow (by omega : 2*d ≠ 0)]
  have H : HasDerivAt (fun c ↦ B c + (Z c)^d + (Z c)^(2*d)*Q c) bDerivative a := by
    convert (hb.add hp).add hr using 1; simp
  exact hz.unique (H.congr_of_eventuallyEq hfix)

/-- Center derivative for the marked (d−1)st-root multiplier coordinate.
The local analytic factor U with U(a)^(d−1)=d is an explicit input from the
normal form, and not an assumption concerning the desired bound. -/
theorem root_multiplier_center_derivative (d : ℕ) {a zDerivative uDerivative ζDerivative : ℂ}
    {Z U ζ : ℂ → ℂ} (hZ0 : Z a = 0)
    (hz : HasDerivAt Z zDerivative a) (hu : HasDerivAt U uDerivative a)
    (hζ : HasDerivAt ζ ζDerivative a) (heq : ζ =ᶠ[𝓝 a] fun c ↦ U c * Z c)
    (hroot : U a ^ (d-1) = (d : ℂ)) :
    ‖ζDerivative‖^(d-1) = (d:ℝ) * ‖zDerivative‖^(d-1) := by
  have H : HasDerivAt (fun c ↦ U c * Z c) (U a * zDerivative) a := by
    convert hu.mul hz using 1
    simp [hZ0]
  have hh := hζ.unique (H.congr_of_eventuallyEq heq)
  rw [hh, norm_mul, mul_pow, ← norm_pow, hroot, Complex.norm_natCast]

end CenterDerivative


section OpenDeformation

open Set

/-- A holomorphic deformation staying in a locus is constant if its initial
value is not interior. This is the actual open-mapping implication used after
a QC conjugacy and its holomorphic Beltrami deformation have been constructed. -/
theorem analyticDeformation_constant {U M : Set ℂ} {g : ℂ → ℂ} {a : ℂ}
    (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U) (ho : IsOpen U)
    (hm : MapsTo g U M) (ha : a ∈ U) (hb : g a ∉ interior M) :
    ∀ b ∈ U, g b = g a := by
  rcases hg.is_constant_or_isOpen hU with ⟨w, hw⟩ | h
  · intro b hbu
    exact (hw b hbu).trans (hw a ha).symm
  · exfalso
    have hsub : g '' U ⊆ M := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact hm hx
    exact hb (interior_maximal hsub (h U (Subset.rfl) ho) ⟨a, ha, rfl⟩)

/-- Maximum modulus transfers a disk bound from the boundary of a compact
parameter copy to the entire copy, for a holomorphic chart defined nearby. -/
theorem compact_boundary_norm_bound {N : Set ℂ} {g : ℂ → ℂ} {r : ℝ}
    (hN : IsCompact N) (hg : DifferentiableOn ℂ g (closure N))
    (hbound : ∀ z ∈ frontier N, ‖g z‖ ≤ r) : ∀ z ∈ N, ‖g z‖ ≤ r := by
  intro z hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hN.isBounded hg.diffContOnCl hbound (subset_closure hz)


end OpenDeformation

section Quantitative

/-- Frame equations ϕ′ = ψ′^d yield lower and upper normalized scale bounds,
expressed without a choice of real root. -/
theorem frame_bounds_power (d : ℕ) (hd : 1 ≤ d)
    (b C D s t : ℝ) (hb : 0 < b) (_hC : 0 < C) (hD : 0 < D)
    (hs₁ : b*D ≤ s) (hs₂ : s ≤ C*D) (ht₁ : b*D ≤ t) (ht₂ : t ≤ C*D)
    (h : t = s ^ d) :
    b ≤ C ^ d * D ^ (d-1) ∧ b ^ d * D ^ (d-1) ≤ C := by
  have hspos : 0 ≤ s := (mul_pos hb hD).le.trans hs₁
  have hupper := pow_le_pow_left₀ hspos hs₂ d
  have hlower := pow_le_pow_left₀ (mul_pos hb hD).le hs₁ d
  rw [← h, mul_pow] at hupper hlower
  have hpow : D ^ d = D ^ (d-1) * D := by
    calc
      D ^ d = D ^ ((d-1)+1) := by congr 1; omega
      _ = D^(d-1)*D := pow_succ _ _
  constructor
  · have k : b*D ≤ C^d * D^d := ht₁.trans hupper
    rw [hpow, ← mul_assoc] at k
    exact le_of_mul_le_mul_right k hD
  · have k : b^d * D^d ≤ C*D := hlower.trans ht₂
    rw [hpow, ← mul_assoc] at k
    exact le_of_mul_le_mul_right k hD

/-- Rotated center and straightening-label candidates contribute at most k²
parameters, even when the map from pairs to parameters is noninjective. -/
theorem candidate_cardinality {α β γ : Type*} [DecidableEq γ] (s : Finset α) (t : Finset β)
    (x : α × β → γ) (k : ℕ) (hs : s.card ≤ k) (ht : t.card ≤ k) :
    ((s ×ˢ t).image x).card ≤ k*k := by
  exact Finset.card_image_le.trans (by rw [Finset.card_product]; exact Nat.mul_le_mul hs ht)

/-- Assigning the same multiplicity bound m to each of at most m zeros has
aggregate degree at most m². -/
theorem multiplicity_budget {ι : Type*} (s : Finset ι) (m : ℕ) (h : s.card ≤ m) :
    (∑ _i ∈ s, m) ≤ m*m := by
  simpa [Finset.sum_const_nat] using Nat.mul_le_mul_right m h


/-- If a product of at most m Blaschke-factor moduli, each raised to exponent m,
is below t^(m²), some factor modulus is below t. -/
theorem small_product_factor {ι : Type*} (s : Finset ι) (m : ℕ) (hcard : s.card ≤ m)
    (f : ι → ℝ) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h : (∏ i ∈ s, f i ^ m) < t ^ (m*m)) :
    ∃ i ∈ s, f i < t := by
  classical
  by_contra! hall
  have hh : (∏ i ∈ s, t ^ m) ≤ ∏ i ∈ s, f i ^ m :=
    Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg ht₀ _) (fun i hi ↦ pow_le_pow_left₀ ht₀ (hall i hi) _)
  rw [Finset.prod_const, ← pow_mul] at hh
  have hpow : t^ (m*m) ≤ t^(m*s.card) := by
    exact pow_le_pow_of_le_one ht₀ ht₁ (Nat.mul_le_mul_left m hcard)
  exact (not_lt_of_ge (hpow.trans hh)) h

/-- Triangle estimate for a finite chain of metric centers. -/
theorem metric_chain_bound {X : Type*} [MetricSpace X] (x : ℕ → X) (n : ℕ) (r : ℝ)
    (h : ∀ i < n, dist (x i) (x (i+1)) ≤ r) :
    dist (x 0) (x n) ≤ n * r := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hn := ih (fun i hi ↦ h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      have hs := h n (Nat.lt_succ_self n)
      calc
        dist (x 0) (x (n+1)) ≤ dist (x 0) (x n) + dist (x n) (x (n+1)) := dist_triangle _ _ _
        _ ≤ n*r + r := add_le_add hn hs
        _ = (n+1 : ℕ)*r := by simp only [Nat.cast_succ]; ring

/-- The connected trace of m open metric balls of a common radius r has
pairwise distances at most 2mr. Proof by distance-function intermediate value
and finite pigeonhole, so no unstated finite graph connectivity input is needed. -/
theorem connected_finite_ball_cover_bound {X : Type*} [MetricSpace X]
    {S : Set X} (hS : IsPreconnected S) (m : ℕ) (r : ℝ) (centers : Fin m → X)
    (cover : ∀ z ∈ S, ∃ i : Fin m, dist z (centers i) < r)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : dist x y ≤ 2 * m * r := by
  classical
  by_contra! H
  obtain ⟨i₀, hi₀⟩ := cover x hx
  have hr : 0 < r := dist_nonneg.trans_lt hi₀
  have sample (i : Fin (m+1)) : ∃ z ∈ S, dist z x = (i.val : ℝ) * (2*r) := by
    have hi : i.val ≤ m := by omega
    have hi' : (i.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
    have hmem : (i.val : ℝ) * (2*r) ∈ Set.Icc (dist x x) (dist y x) := by
      constructor
      · simp only [dist_self]; positivity
      · rw [dist_comm y x]
        have hbound := mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ 2*r)
        linarith
    exact hS.intermediate_value hx hy (continuous_id.dist continuous_const).continuousOn hmem
  choose z hz hval using sample
  choose k hk using fun i : Fin (m+1) ↦ cover (z i) (hz i)
  have injective_k : Function.Injective k := by
    intro i j hij
    by_contra! hne
    have hs : i.val ≠ j.val := by
      intro hv
      exact hne (Fin.ext hv)
    have dist_small : dist (z i) (z j) < 2*r := by
      calc
        dist (z i) (z j) ≤ dist (z i) (centers (k i)) + dist (centers (k i)) (z j) := dist_triangle _ _ _
        _ < r+r := by
          apply add_lt_add (hk i)
          rw [hij, dist_comm]
          exact hk j
        _ = 2*r := by ring
    have dist_diff := abs_dist_sub_le (z i) (z j) x
    rw [hval i, hval j] at dist_diff
    have spacing : 2*r ≤ |(i.val : ℝ)*(2*r) - (j.val : ℝ)*(2*r)| := by
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · have hcast : (i.val : ℝ)+1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hmul := mul_le_mul_of_nonneg_right hcast (by positivity : 0 ≤ 2*r)
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      · have hcast : (j.val : ℝ)+1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have hmul := mul_le_mul_of_nonneg_right hcast (by positivity : 0 ≤ 2*r)
        exact le_trans (by linarith) (le_abs_self _)
    exact (not_lt_of_ge (spacing.trans dist_diff)) dist_small
  have hcard := Fintype.card_le_of_injective k injective_k
  simp only [Fintype.card_fin] at hcard
  omega


end Quantitative

end GeneralMultibrot.RigidityQuantitative
