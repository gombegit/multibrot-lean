module

public import GeneralMultibrot.Base
public import GeneralMultibrot.PowerCovering

@[expose] public section

/-! # Covering maps for the actual unicritical family

This specializes the verified d-th power lemmas to the actual map
f_{d,c}(z)=z^d+c, with arbitrary complex c, and to varying parameters.
A noncritical marked value has exactly d distinct preimages. All homotopy
statements preserve the actual value and the actual parameter, not a
quadratic model or a chosen global root branch.
-/

open Set Topology Function Polynomial
open scoped BigOperators
open GeneralMultibrot.PowerCovering

namespace GeneralMultibrot.PolynomialCovering

/-- The critical value of the actual unicritical map for positive d. -/
@[simp] theorem criticalIter_zero {d : ℕ} (hd : 0 < d) (c : ℂ) :
    criticalIter d c 0 = c := by
  simp [criticalIter, zero_pow hd.ne']

/-- Addition of c identifies the punctured complex plane with the plane
punctured at the actual critical value. -/
def translatePuncture (c : ℂ) : {z : ℂ // z ≠ 0} ≃ₜ {w : ℂ // w ≠ c} where
  toFun z := ⟨(z : ℂ) + c, fun h => z.2 (add_right_cancel (h.trans (zero_add c).symm))⟩
  invFun w := ⟨(w : ℂ) - c, sub_ne_zero.mpr w.2⟩
  left_inv z := Subtype.ext (add_sub_cancel_right (z : ℂ) c)
  right_inv w := Subtype.ext (sub_add_cancel (w : ℂ) c)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual unicritical polynomial restricted away from its sole
critical point and its critical value. -/
def criticalIter_punctured (d : ℕ) (c : ℂ) :
    {z : ℂ // z ≠ 0} → {w : ℂ // w ≠ c} :=
  translatePuncture c ∘ puncturedPowerMap d

@[simp] theorem criticalIter_punctured_val (d : ℕ) (c : ℂ)
    (z : {z : ℂ // z ≠ 0}) :
    (criticalIter_punctured d c z : ℂ) = criticalIter d c z := rfl

theorem criticalIter_punctured_isCovering (d : ℕ) (hd : 0 < d) (c : ℂ) :
    IsCoveringMap (criticalIter_punctured d c) :=
  (puncturedPowerMap_isCovering d hd).homeomorph_comp (translatePuncture c)

/-- Ambient covering-map version, on exactly the complement of the
critical value. -/
theorem criticalIter_isCoveringMapOn (d : ℕ) (hd : 0 < d) (c : ℂ) :
    IsCoveringMapOn (criticalIter d c) ({c}ᶜ : Set ℂ) := by
  have h := (isCoveringMapOn_npow (𝕜 := ℂ) d
    (Nat.cast_ne_zero.mpr hd.ne')).homeomorph_comp (Homeomorph.addRight c)
  convert h using 1
  · rfl
  · ext w
    change w ≠ c ↔ w - c ≠ 0
    exact sub_ne_zero.symm

/-- The actual polynomial is surjective, including at its critical value. -/
theorem criticalIter_surjective (d : ℕ) (hd : 0 < d) (c : ℂ) :
    Surjective (criticalIter d c) := by
  intro w
  refine ⟨(w - c) ^ ((d : ℂ)⁻¹), ?_⟩
  rw [criticalIter, Complex.cpow_nat_inv_pow _ hd.ne', sub_add_cancel]

theorem criticalIter_punctured_surjective (d : ℕ) (hd : 0 < d) (c : ℂ) :
    Surjective (criticalIter_punctured d c) :=
  (translatePuncture c).surjective.comp (puncturedPowerMap_surjective d hd)

/-- Translation of the target identifies the full actual polynomial fiber
with a power fiber. No zero point was removed for this equality. -/
def criticalIter_fiberEquiv (d : ℕ) (c w : ℂ) :
    {z : ℂ // criticalIter d c z = w} ≃ {z : ℂ // z ^ d = w - c} :=
  Equiv.subtypeEquivRight fun z => by
    change z ^ d + c = w ↔ z ^ d = w - c
    exact (eq_sub_iff_add_eq).symm

theorem criticalIter_fiber_natCard (d : ℕ) (hd : 0 < d) (c w : ℂ) (hw : w ≠ c) :
    Nat.card {z : ℂ // criticalIter d c z = w} = d :=
  (Nat.card_congr (criticalIter_fiberEquiv d c w)).trans
    (powerFiber_natCard d hd (w - c) (sub_ne_zero.mpr hw))

/-- Exactly d points in every fiber of the actual punctured covering. -/
theorem criticalIter_punctured_fiber_natCard (d : ℕ) (hd : 0 < d)
    (c : ℂ) (w : {w : ℂ // w ≠ c}) :
    Nat.card {z : {z : ℂ // z ≠ 0} // criticalIter_punctured d c z = w} = d := by
  let e : {z : {z : ℂ // z ≠ 0} // criticalIter_punctured d c z = w} ≃
      {z : {z : ℂ // z ≠ 0} // puncturedPowerMap d z = (translatePuncture c).symm w} :=
    Equiv.subtypeEquivRight fun z => by
      change translatePuncture c (puncturedPowerMap d z) = w ↔
        puncturedPowerMap d z = (translatePuncture c).symm w
      constructor
      · intro h; simpa using congrArg (translatePuncture c).symm h
      · intro h; rw [h]; exact (translatePuncture c).apply_symm_apply _
  exact (Nat.card_congr e).trans
    (puncturedPowerMap_fiber_natCard d hd ((translatePuncture c).symm w))

/-- Rotations by d-th roots of unity preserve the actual polynomial. -/
theorem criticalIter_rotation (d : ℕ) (c z ζ : ℂ) (hζ : ζ ^ d = 1) :
    criticalIter d c (ζ * z) = criticalIter d c z := by
  rw [criticalIter, criticalIter, mul_pow, hζ, one_mul]

/-- Conversely, equal noncritical images differ by a root-of-unity
rotation, and the rotation is unique. -/
theorem criticalIter_eq_iff_rotation {d : ℕ}
    {c z b : ℂ} (hb : b ≠ 0) :
    criticalIter d c z = criticalIter d c b ↔
      ∃! ζ : ℂ, ζ ^ d = 1 ∧ z = ζ * b := by
  constructor
  · intro he
    have hpow : z ^ d = b ^ d := add_right_cancel he
    let ζ := z / b
    have hζ : ζ ^ d = 1 := by
      dsimp [ζ]
      rw [div_pow, hpow, div_self (pow_ne_zero d hb)]
    have hzb : z = ζ * b := (div_mul_cancel₀ z hb).symm
    refine ⟨ζ, ⟨hζ, hzb⟩, ?_⟩
    intro ξ hξ
    exact mul_right_cancel₀ hb (hξ.2.symm.trans hzb)
  · rintro ⟨ζ, hζ, _⟩
    rw [hζ.2]
    exact criticalIter_rotation d c b ζ hζ.1

/-- The full fiber at the critical value is the singleton {0}; all other
fibers have exactly d points as proved above. -/
theorem criticalIter_critical_fiber (d : ℕ) (hd : 0 < d) (c : ℂ) :
    {z : ℂ | criticalIter d c z = c} = {0} := by
  ext z
  simp [criticalIter, hd.ne']


/-! # Actual finite iterates

The exceptional values are exactly the first n positive critical orbit
values for f^[n], even if some of those orbit values coincide. Off this
set the iterate is a covering with d^n distinct preimages. -/

/-- The polynomial for the actual nth iterate. -/
noncomputable def iteratedPolynomial (d : ℕ) (c : ℂ) : ℕ → ℂ[X]
  | 0 => X
  | n + 1 => (X ^ d + C c).comp (iteratedPolynomial d c n)

@[simp] theorem iteratedPolynomial_eval (d : ℕ) (c z : ℂ) (n : ℕ) :
    (iteratedPolynomial d c n).eval z = (criticalIter d c)^[n] z := by
  induction n with
  | zero => simp [iteratedPolynomial]
  | succ n ih =>
    simp [iteratedPolynomial, ih, Function.iterate_succ_apply', criticalIter]

theorem iteratedPolynomial_derivative_succ (d : ℕ) (c z : ℂ) (n : ℕ) :
    ((iteratedPolynomial d c (n + 1)).derivative).eval z =
      ((iteratedPolynomial d c n).derivative).eval z *
        ((d : ℂ) * ((criticalIter d c)^[n] z) ^ (d - 1)) := by
  change (derivative ((X ^ d + C c).comp (iteratedPolynomial d c n))).eval z = _
  rw [derivative_comp]
  simp [derivative_X_pow]

/-- For degree at least two, the derivative of the actual iterate vanishes
exactly when one of its first n orbit points is 0. -/
theorem iteratedPolynomial_derivative_eq_zero_iff {d : ℕ} (hd : 2 ≤ d)
    (c z : ℂ) (n : ℕ) :
    ((iteratedPolynomial d c n).derivative).eval z = 0 ↔
      ∃ j : ℕ, j < n ∧ (criticalIter d c)^[j] z = 0 := by
  induction n with
  | zero => simp [iteratedPolynomial]
  | succ n ih =>
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1 : d - 1 ≠ 0 := by omega
    rw [iteratedPolynomial_derivative_succ, mul_eq_zero, ih, mul_eq_zero]
    simp only [hd0, false_or, pow_eq_zero_iff hd1]
    constructor
    · rintro (⟨j, hj, he⟩ | he)
      · exact ⟨j, by omega, he⟩
      · exact ⟨n, by omega, he⟩
    · rintro ⟨j, hj, he⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact Or.inl ⟨j, hj, he⟩
      · exact Or.inr he

/-- The set, not the multiset, of the first n positive critical-orbit
values. Repeated postcritical values are not counted multiple times. -/
def criticalValueSet (d : ℕ) (c : ℂ) (n : ℕ) : Set ℂ :=
  criticalOrbit d c '' Set.Icc 1 n

theorem not_mem_criticalValueSet_iff {d : ℕ} {c w : ℂ} {n : ℕ} :
    w ∉ criticalValueSet d c n ↔
      ∀ j : ℕ, 0 < j → j ≤ n → w ≠ criticalOrbit d c j := by
  constructor
  · intro hw j hj0 hjn he
    exact hw ⟨j, ⟨hj0, hjn⟩, he.symm⟩
  · intro h hw
    obtain ⟨j, hj, he⟩ := hw
    exact h j hj.1 hj.2 he.symm

/-- Exact set of critical values of the actual iterate polynomial. -/
theorem iterate_exact_critical_values {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ) :
    (iteratedPolynomial d c n).eval ''
        {z | ((iteratedPolynomial d c n).derivative).eval z = 0} =
      criticalValueSet d c n := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨j, hj, he⟩ := (iteratedPolynomial_derivative_eq_zero_iff hd c z n).mp hz
    refine ⟨n - j, ⟨by omega, by omega⟩, ?_⟩
    calc
      criticalOrbit d c (n - j) = (criticalIter d c)^[n - j] 0 := rfl
      _ = (criticalIter d c)^[n - j] ((criticalIter d c)^[j] z) := by rw [he]
      _ = (criticalIter d c)^[n - j + j] z := (Function.iterate_add_apply (criticalIter d c) (n - j) j z).symm
      _ = (criticalIter d c)^[n] z := by rw [Nat.sub_add_cancel hj.le]
      _ = (iteratedPolynomial d c n).eval z := (iteratedPolynomial_eval d c z n).symm
  · rintro ⟨k, hk, rfl⟩
    have hk0 : 0 < k := hk.1
    have hkn : k ≤ n := hk.2
    obtain ⟨z, hz⟩ := (criticalIter_surjective d (by omega) c).iterate (n - k) 0
    refine ⟨z, (iteratedPolynomial_derivative_eq_zero_iff hd c z n).mpr
      ⟨n - k, by omega, hz⟩, ?_⟩
    change (iteratedPolynomial d c n).eval z = criticalOrbit d c k
    rw [iteratedPolynomial_eval]
    calc
      (criticalIter d c)^[n] z = (criticalIter d c)^[k + (n - k)] z := by
        have hsum : k + (n - k) = n := by omega
        rw [hsum]
      _ = (criticalIter d c)^[k] ((criticalIter d c)^[n - k] z) := Function.iterate_add_apply (criticalIter d c) k (n - k) z
      _ = (criticalIter d c)^[k] 0 := by rw [hz]
      _ = criticalOrbit d c k := rfl

/-- Actual nth iterate as a covering on the complement of its precisely
identified critical-value set. This uses Mathlib's proved polynomial
covering theorem, not an assumed composition of arbitrary coverings. -/
theorem iterate_isCoveringMapOn {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ) :
    IsCoveringMapOn (criticalIter d c)^[n] (criticalValueSet d c n)ᶜ := by
  have h := (iteratedPolynomial d c n).isCoveringMapOn_eval
  rw [iterate_exact_critical_values hd c n] at h
  convert h using 1
  funext z
  exact (iteratedPolynomial_eval d c z n).symm

/-- A target avoiding the first n+1 critical values is noncritical for one
step, and every one-step preimage avoids the first n critical values. -/
theorem preimage_avoids_earlier {d n : ℕ} {c y w : ℂ}
    (hw : w ∉ criticalValueSet d c (n + 1))
    (hy : criticalIter d c y = w) :
    y ∉ criticalValueSet d c n := by
  intro hm
  obtain ⟨j, hj, hjy⟩ := hm
  have hj0 : 1 ≤ j := hj.1
  have hjn : j ≤ n := hj.2
  apply hw
  refine ⟨j + 1, ⟨by omega, by omega⟩, ?_⟩
  rw [criticalOrbit_succ, hjy]
  exact hy

theorem avoids_criticalValue_of_avoids_iterate {d n : ℕ} (hd : 0 < d) {c w : ℂ}
    (hw : w ∉ criticalValueSet d c (n + 1)) : w ≠ c := by
  intro h
  exact hw ⟨1, ⟨le_rfl, by omega⟩, (criticalOrbit_one_of_pos hd c).trans h.symm⟩

/-- Splitting the actual (n+1)-iterate fiber into one-step fibers and
actual n-iterate fibers gives a type equivalence, without multiplicity. -/
def iterateFiberSplit (d : ℕ) (c w : ℂ) (n : ℕ) :
    {z : ℂ // (criticalIter d c)^[n + 1] z = w} ≃
      Σ y : {y : ℂ // criticalIter d c y = w},
        {z : ℂ // (criticalIter d c)^[n] z = (y : ℂ)} where
  toFun z := ⟨⟨(criticalIter d c)^[n] z, by
      simpa only [Function.iterate_succ_apply'] using z.2⟩, ⟨z, rfl⟩⟩
  invFun yz := ⟨yz.2, by rw [Function.iterate_succ_apply', yz.2.2]; exact yz.1.2⟩
  left_inv z := Subtype.ext rfl
  right_inv := by
    rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    dsimp
    change (criticalIter d c)^[n] z = y at hz
    subst y
    rfl

/-- The actual nth iterate has exactly d^n distinct preimages of every
target that avoids its critical values. This is a fiber count, not
a polynomial multiplicity count. -/
theorem iterate_fiber_natCard {d : ℕ} (hd : 0 < d) (c : ℂ) (n : ℕ)
    (w : ℂ) (hw : w ∉ criticalValueSet d c n) :
    Nat.card {z : ℂ // (criticalIter d c)^[n] z = w} = d ^ n := by
  classical
  induction n generalizing w with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero]
    exact (Nat.card_congr (Equiv.Set.singleton.{1} w)).trans (by simp)
  | succ n ih =>
    have hcard : Nat.card {y : ℂ // criticalIter d c y = w} = d :=
      criticalIter_fiber_natCard d hd c w (avoids_criticalValue_of_avoids_iterate hd hw)
    let : Finite {y : ℂ // criticalIter d c y = w} :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact hd.ne')
    let : Fintype {y : ℂ // criticalIter d c y = w} := Fintype.ofFinite _
    have hpre (y : {y : ℂ // criticalIter d c y = w}) :
        Nat.card {z : ℂ // (criticalIter d c)^[n] z = (y : ℂ)} = d ^ n :=
      ih y (preimage_avoids_earlier hw y.2)
    let _ (y : {y : ℂ // criticalIter d c y = w}) :
        Finite {z : ℂ // (criticalIter d c)^[n] z = (y : ℂ)} :=
      Nat.finite_of_card_ne_zero (by rw [hpre y]; exact pow_ne_zero n hd.ne')
    calc
      _ = Nat.card (Σ y : {y : ℂ // criticalIter d c y = w},
          {z : ℂ // (criticalIter d c)^[n] z = (y : ℂ)}) :=
        Nat.card_congr (iterateFiberSplit d c w n)
      _ = ∑ y : {y : ℂ // criticalIter d c y = w},
          Nat.card {z : ℂ // (criticalIter d c)^[n] z = (y : ℂ)} := Nat.card_sigma
      _ = ∑ _ : {y : ℂ // criticalIter d c y = w}, d ^ n := by simp only [hpre]
      _ = d ^ (n + 1) := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
        simp [pow_succ, Nat.mul_comm]

section Moving

variable {Y : Type*} [TopologicalSpace Y]

/-- The actual map may vary simultaneously in the parameter c and the
marked point z without losing continuity. -/
theorem continuousOn_iterate_moving_parameter (d n : ℕ) {A : Set Y}
    {c z : Y → ℂ} (hc : ContinuousOn c A) (hz : ContinuousOn z A) :
    ContinuousOn (fun x => (criticalIter d (c x))^[n] (z x)) A := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have e : (fun x => (criticalIter d (c x))^[n + 1] (z x)) =
        (fun x => (criticalIter d (c x))^[n] (z x)) ^ d + c := by
      funext x
      simp only [Function.iterate_succ_apply', criticalIter, Pi.pow_apply, Pi.add_apply]
    rw [e]
    exact (ih.pow d).add hc

/-- Lift an actual marked-value homotopy over a moving complex parameter,
assuming only that the marked value avoids the moving critical value. -/
theorem lift_moving_parameter {d : ℕ} (hd : 0 < d) {A : Set Y}
    {c g : ℝ × Y → ℂ}
    (hc : ContinuousOn c (Icc 0 1 ×ˢ A))
    (hg : ContinuousOn g (Icc 0 1 ×ˢ A))
    (havoid : ∀ x ∈ Icc 0 1 ×ˢ A, g x ≠ c x)
    {r₀ : Y → ℂ} (hr₀ : ContinuousOn r₀ A)
    (hinit : ∀ z ∈ A, criticalIter d (c (0, z)) (r₀ z) = g (0, z)) :
    ∃ r : ℝ × Y → ℂ, ContinuousOn r (Icc 0 1 ×ˢ A) ∧
      (∀ x ∈ Icc 0 1 ×ˢ A, criticalIter d (c x) (r x) = g x) ∧
      ∀ z ∈ A, r (0, z) = r₀ z := by
  obtain ⟨r, hr, hp, hi⟩ := lift_npow hd (hg.sub hc)
    (fun x hx => sub_ne_zero.mpr (havoid x hx)) hr₀
    (fun z hz => eq_sub_of_add_eq (hinit z hz))
  exact ⟨r, hr, fun x hx => (eq_sub_iff_add_eq).mp (hp x hx), hi⟩

/-- Two lifts of the same moving marked value over the same moving parameter
agree on the whole product domain when their initial roots agree. -/
theorem lift_moving_parameter_unique {d : ℕ} (hd : 0 < d) {A : Set Y}
    {c g r r' : ℝ × Y → ℂ}
    (hr : ContinuousOn r (Icc 0 1 ×ˢ A))
    (hr' : ContinuousOn r' (Icc 0 1 ×ˢ A))
    (hp : ∀ x ∈ Icc 0 1 ×ˢ A, criticalIter d (c x) (r x) = g x)
    (hp' : ∀ x ∈ Icc 0 1 ×ˢ A, criticalIter d (c x) (r' x) = g x)
    (havoid : ∀ x ∈ Icc 0 1 ×ˢ A, g x ≠ c x)
    (he : ∀ z ∈ A, r (0, z) = r' (0, z)) :
    EqOn r r' (Icc 0 1 ×ˢ A) :=
  lifted_root_unique hd hr hr'
    (fun x hx => add_right_cancel ((hp x hx).trans (hp' x hx).symm))
    (fun x hx hz => havoid x hx (by simpa [hz, criticalIter, zero_pow hd.ne']
      using (hp' x hx).symm)) he

/-- For a preconnected family of moving parameters and moving values,
if their difference is a loop, the lift has one common d-th root of unity
as endpoint factor. The parameter c itself may move nontrivially. -/
theorem lift_moving_parameter_uniform_deck {d : ℕ} (hd : 0 < d)
    {A : Set Y} (hA : IsPreconnected A)
    {c g : ℝ × Y → ℂ}
    (hc : ContinuousOn c (Icc 0 1 ×ˢ A))
    (hg : ContinuousOn g (Icc 0 1 ×ˢ A))
    (havoid : ∀ x ∈ Icc 0 1 ×ˢ A, g x ≠ c x)
    (hloop : ∀ z ∈ A, g (1, z) - c (1, z) = g (0, z) - c (0, z))
    {r₀ : Y → ℂ} (hr₀ : ContinuousOn r₀ A)
    (hinit : ∀ z ∈ A, criticalIter d (c (0, z)) (r₀ z) = g (0, z)) :
    ∃ r : ℝ × Y → ℂ, ContinuousOn r (Icc 0 1 ×ˢ A) ∧
      (∀ x ∈ Icc 0 1 ×ˢ A, criticalIter d (c x) (r x) = g x) ∧
      (∀ z ∈ A, r (0, z) = r₀ z) ∧
      ∃ ζ : ℂ, ζ ^ d = 1 ∧ ∀ z ∈ A, r (1, z) = ζ * r₀ z := by
  obtain ⟨r, hr, hp, hi, hζ⟩ := lift_npow_loop_uniform_deck hd hA (hg.sub hc)
    (fun x hx => sub_ne_zero.mpr (havoid x hx)) hloop hr₀
    (fun z hz => eq_sub_of_add_eq (hinit z hz))
  exact ⟨r, hr, fun x hx => (eq_sub_iff_add_eq).mp (hp x hx), hi, hζ⟩


/-- On any preconnected parameter domain, two preimages of the same
moving noncritical value which coincide at one point coincide everywhere. -/
theorem moving_parameter_roots_eqOn {d : ℕ} (hd : 0 < d) {A : Set Y}
    (hA : IsPreconnected A) {c g r r' : Y → ℂ}
    (hr : ContinuousOn r A) (hr' : ContinuousOn r' A)
    (hp : ∀ x ∈ A, criticalIter d (c x) (r x) = g x)
    (hp' : ∀ x ∈ A, criticalIter d (c x) (r' x) = g x)
    (havoid : ∀ x ∈ A, g x ≠ c x)
    {y : Y} (hy : y ∈ A) (he : r y = r' y) :
    EqOn r r' A :=
  eq_of_npow_eq hd hA hr hr'
    (fun x hx => add_right_cancel ((hp x hx).trans (hp' x hx).symm))
    (fun x hx hz => havoid x hx (by simpa [hz, criticalIter, zero_pow hd.ne']
      using (hp' x hx).symm)) hy he

/-- Existence of a continuously lifted preimage under the actual nth
iterate with moving c and marked values. The only excluded targets are
the positive critical orbit values of the corresponding moving iterate. -/
theorem lift_moving_parameter_iterate {d : ℕ} (hd : 0 < d) (n : ℕ)
    {A : Set Y} {c g : ℝ × Y → ℂ}
    (hc : ContinuousOn c (Icc 0 1 ×ˢ A))
    (hg : ContinuousOn g (Icc 0 1 ×ˢ A))
    (havoid : ∀ x ∈ Icc 0 1 ×ˢ A, g x ∉ criticalValueSet d (c x) n)
    {r₀ : Y → ℂ} (hr₀ : ContinuousOn r₀ A)
    (hinit : ∀ z ∈ A, (criticalIter d (c (0, z)))^[n] (r₀ z) = g (0, z)) :
    ∃ r : ℝ × Y → ℂ, ContinuousOn r (Icc 0 1 ×ˢ A) ∧
      (∀ x ∈ Icc 0 1 ×ˢ A, (criticalIter d (c x))^[n] (r x) = g x) ∧
      ∀ z ∈ A, r (0, z) = r₀ z := by
  induction n generalizing g with
  | zero =>
    exact ⟨g, hg, by simp, fun z hz => by simpa using (hinit z hz).symm⟩
  | succ n ih =>
    let q₀ : Y → ℂ := fun z => (criticalIter d (c (0, z)))^[n] (r₀ z)
    have hc0 : ContinuousOn (fun z : Y => c (0, z)) A :=
      hc.comp (by fun_prop) (fun z hz => ⟨by simp, hz⟩)
    have hq₀ : ContinuousOn q₀ A := continuousOn_iterate_moving_parameter d n hc0 hr₀
    have hqinit : ∀ z ∈ A, criticalIter d (c (0, z)) (q₀ z) = g (0, z) := by
      intro z hz
      simpa only [Function.iterate_succ_apply', q₀] using hinit z hz
    obtain ⟨q, hq, hqvalue, hqstart⟩ :=
      lift_moving_parameter hd hc hg
        (fun x hx => avoids_criticalValue_of_avoids_iterate hd (havoid x hx))
        hq₀ hqinit
    have hqavoid : ∀ x ∈ Icc 0 1 ×ˢ A, q x ∉ criticalValueSet d (c x) n :=
      fun x hx => preimage_avoids_earlier (havoid x hx) (hqvalue x hx)
    have hinit' : ∀ z ∈ A, (criticalIter d (c (0, z)))^[n] (r₀ z) = q (0, z) :=
      fun z hz => (hqstart z hz).symm
    obtain ⟨r, hr, hrvalue, hrstart⟩ := ih hq hqavoid hinit'
    refine ⟨r, hr, ?_, hrstart⟩
    intro x hx
    rw [Function.iterate_succ_apply', hrvalue x hx]
    exact hqvalue x hx

/-- Generalized root uniqueness for actual iterates with a moving
parameter on a preconnected set. It also proves that two distinct
initial marked lifts can never merge along a connected motion
avoiding the actual critical-value set. -/
theorem moving_iterate_roots_eqOn {d : ℕ} (hd : 0 < d) (n : ℕ)
    {A : Set Y} (hA : IsPreconnected A) {c g r r' : Y → ℂ}
    (hc : ContinuousOn c A) (hr : ContinuousOn r A) (hr' : ContinuousOn r' A)
    (hp : ∀ x ∈ A, (criticalIter d (c x))^[n] (r x) = g x)
    (hp' : ∀ x ∈ A, (criticalIter d (c x))^[n] (r' x) = g x)
    (havoid : ∀ x ∈ A, g x ∉ criticalValueSet d (c x) n)
    {y : Y} (hy : y ∈ A) (he : r y = r' y) :
    EqOn r r' A := by
  induction n generalizing g with
  | zero =>
    intro x hx
    simpa only [Function.iterate_zero, id_eq] using (hp x hx).trans (hp' x hx).symm
  | succ n ih =>
    let q : Y → ℂ := fun x => (criticalIter d (c x))^[n] (r x)
    let q' : Y → ℂ := fun x => (criticalIter d (c x))^[n] (r' x)
    have hq : ContinuousOn q A := continuousOn_iterate_moving_parameter d n hc hr
    have hq' : ContinuousOn q' A := continuousOn_iterate_moving_parameter d n hc hr'
    have hqvalue : ∀ x ∈ A, criticalIter d (c x) (q x) = g x := by
      intro x hx
      simpa only [Function.iterate_succ_apply', q] using hp x hx
    have hqvalue' : ∀ x ∈ A, criticalIter d (c x) (q' x) = g x := by
      intro x hx
      simpa only [Function.iterate_succ_apply', q'] using hp' x hx
    have hqq : q y = q' y := by dsimp [q, q']; rw [he]
    have hqe : EqOn q q' A := moving_parameter_roots_eqOn hd hA hq hq'
      hqvalue hqvalue'
      (fun x hx => avoids_criticalValue_of_avoids_iterate hd (havoid x hx)) hy hqq
    have hqavoid : ∀ x ∈ A, q x ∉ criticalValueSet d (c x) n :=
      fun x hx => preimage_avoids_earlier (havoid x hx) (hqvalue x hx)
    exact ih (fun x _ => rfl) (fun x hx => (hqe hx).symm) hqavoid

/-- Uniqueness on the entire homotopy domain of the lifted actual iterate
when the initial marked roots coincide. -/
theorem lift_moving_parameter_iterate_unique {d : ℕ} (hd : 0 < d) (n : ℕ)
    {A : Set Y} {c g r r' : ℝ × Y → ℂ}
    (hc : ContinuousOn c (Icc 0 1 ×ˢ A))
    (hr : ContinuousOn r (Icc 0 1 ×ˢ A))
    (hr' : ContinuousOn r' (Icc 0 1 ×ˢ A))
    (hp : ∀ x ∈ Icc 0 1 ×ˢ A, (criticalIter d (c x))^[n] (r x) = g x)
    (hp' : ∀ x ∈ Icc 0 1 ×ˢ A, (criticalIter d (c x))^[n] (r' x) = g x)
    (havoid : ∀ x ∈ Icc 0 1 ×ˢ A, g x ∉ criticalValueSet d (c x) n)
    (he : ∀ z ∈ A, r (0, z) = r' (0, z)) :
    EqOn r r' (Icc 0 1 ×ˢ A) := by
  intro x hx
  have hcont : ∀ {q : ℝ × Y → ℂ}, ContinuousOn q (Icc 0 1 ×ˢ A) →
      ContinuousOn (fun t : ℝ => q (t, x.2)) (Icc 0 1) :=
    fun hq => hq.comp (by fun_prop) (fun t ht => ⟨ht, hx.2⟩)
  exact moving_iterate_roots_eqOn hd n isPreconnected_Icc (hcont hc) (hcont hr) (hcont hr')
    (fun t ht => hp (t, x.2) ⟨ht, hx.2⟩)
    (fun t ht => hp' (t, x.2) ⟨ht, hx.2⟩)
    (fun t ht => havoid (t, x.2) ⟨ht, hx.2⟩)
    (show (0 : ℝ) ∈ Icc 0 1 by simp) (he x.2 hx.2) hx.1


/-- If d^n distinct labels satisfy the actual noncritical iterate
preimage equation, they enumerate the entire fiber bijectively. -/
theorem iterate_marked_bijective {d : ℕ} (hd : 0 < d) (n : ℕ)
    {ι : Type*} (hcard : Nat.card ι = d ^ n)
    (c w : ℂ) (hw : w ∉ criticalValueSet d c n)
    (r : ι → ℂ) (hr : ∀ i, (criticalIter d c)^[n] (r i) = w)
    (hinj : Injective r) :
    Bijective (fun i => (⟨r i, hr i⟩ : {z : ℂ // (criticalIter d c)^[n] z = w})) := by
  have hC := iterate_fiber_natCard hd c n w hw
  let : Finite {z : ℂ // (criticalIter d c)^[n] z = w} :=
    Nat.finite_of_card_ne_zero (by rw [hC]; exact pow_ne_zero n hd.ne')
  exact (Nat.bijective_iff_injective_and_card _).mpr
    ⟨fun i j he => hinj (congrArg Subtype.val he), hcard.trans hC.symm⟩

/-- A full set of d^n initial labels of an actual noncritical iterate
fiber lifts continuously over moving parameters and marked values.
At every time and parameter, the extended labels are still a bijection
onto the entire actual fiber. In particular, no distinct sheets merge
or disappear. -/
theorem lift_moving_parameter_iterate_marked {d : ℕ} (hd : 0 < d) (n : ℕ)
    {ι : Type*} (hcard : Nat.card ι = d ^ n)
    {A : Set Y} {c g : ℝ × Y → ℂ}
    (hc : ContinuousOn c (Icc 0 1 ×ˢ A))
    (hg : ContinuousOn g (Icc 0 1 ×ˢ A))
    (havoid : ∀ x ∈ Icc 0 1 ×ˢ A, g x ∉ criticalValueSet d (c x) n)
    (r₀ : ι → Y → ℂ) (hr₀ : ∀ i, ContinuousOn (r₀ i) A)
    (hinit : ∀ i z, z ∈ A → (criticalIter d (c (0, z)))^[n] (r₀ i z) = g (0, z))
    (hinj : ∀ z ∈ A, Injective (fun i => r₀ i z)) :
    ∃ (r : ι → ℝ × Y → ℂ)
      (hvalue : ∀ i x, x ∈ Icc 0 1 ×ˢ A →
        (criticalIter d (c x))^[n] (r i x) = g x),
      (∀ i, ContinuousOn (r i) (Icc 0 1 ×ˢ A)) ∧
      (∀ i z, z ∈ A → r i (0, z) = r₀ i z) ∧
      ∀ x (hx : x ∈ Icc 0 1 ×ˢ A),
        Bijective (fun i =>
          (⟨r i x, hvalue i x hx⟩ : {v : ℂ // (criticalIter d (c x))^[n] v = g x})) := by
  classical
  choose r hcont hvalue hstart using fun i : ι =>
    lift_moving_parameter_iterate hd n hc hg havoid (hr₀ i) (hinit i)
  refine ⟨r, hvalue, hcont, hstart, ?_⟩
  intro x hx
  apply iterate_marked_bijective hd n hcard (c x) (g x) (havoid x hx)
  intro i j hij
  have hcontSlice : ∀ {q : ℝ × Y → ℂ}, ContinuousOn q (Icc 0 1 ×ˢ A) →
      ContinuousOn (fun t : ℝ => q (t, x.2)) (Icc 0 1) :=
    fun hq => hq.comp (by fun_prop) (fun t ht => ⟨ht, hx.2⟩)
  have he := moving_iterate_roots_eqOn hd n isPreconnected_Icc
    (hcontSlice hc) (hcontSlice (hcont i)) (hcontSlice (hcont j))
    (fun t ht => hvalue i (t, x.2) ⟨ht, hx.2⟩)
    (fun t ht => hvalue j (t, x.2) ⟨ht, hx.2⟩)
    (fun t ht => havoid (t, x.2) ⟨ht, hx.2⟩) hx.1 hij
  have he0 : r i (0, x.2) = r j (0, x.2) := he (by simp)
  rw [hstart i x.2 hx.2, hstart j x.2 hx.2] at he0
  exact hinj x.2 hx.2 he0

/-- Uniform permutation of the full actual d^n-sheet labeling over a
preconnected parameter family of loops. Both the moving parameter and the
moving marked value close at time 1; their lift need not. The endpoint
permutation is independent of the parameter. -/
theorem lift_moving_parameter_iterate_marked_loop {d : ℕ} (hd : 0 < d) (n : ℕ)
    {ι : Type*} (hcard : Nat.card ι = d ^ n)
    {A : Set Y} (hA : IsPreconnected A) {c g : ℝ × Y → ℂ}
    (hc : ContinuousOn c (Icc 0 1 ×ˢ A))
    (hg : ContinuousOn g (Icc 0 1 ×ˢ A))
    (havoid : ∀ x ∈ Icc 0 1 ×ˢ A, g x ∉ criticalValueSet d (c x) n)
    (hcloop : ∀ z ∈ A, c (1, z) = c (0, z))
    (hgloop : ∀ z ∈ A, g (1, z) = g (0, z))
    (r₀ : ι → Y → ℂ) (hr₀ : ∀ i, ContinuousOn (r₀ i) A)
    (hinit : ∀ i z, z ∈ A → (criticalIter d (c (0, z)))^[n] (r₀ i z) = g (0, z))
    (hinj : ∀ z ∈ A, Injective (fun i => r₀ i z)) :
    ∃ r : ι → ℝ × Y → ℂ,
      (∀ i, ContinuousOn (r i) (Icc 0 1 ×ˢ A)) ∧
      (∀ i x, x ∈ Icc 0 1 ×ˢ A → (criticalIter d (c x))^[n] (r i x) = g x) ∧
      (∀ i z, z ∈ A → r i (0, z) = r₀ i z) ∧
      ∃ π : Equiv.Perm ι, ∀ i z, z ∈ A → r i (1, z) = r₀ (π i) z := by
  classical
  obtain ⟨r, hvalue, hcont, hstart, hbij⟩ :=
    lift_moving_parameter_iterate_marked hd n hcard hc hg havoid r₀ hr₀ hinit hinj
  refine ⟨r, hcont, hvalue, hstart, ?_⟩
  rcases A.eq_empty_or_nonempty with hE | ⟨y, hy⟩
  · exact ⟨Equiv.refl ι, fun i z hz => by rw [hE] at hz; exact hz.elim⟩
  · have ht0 : (0 : ℝ) ∈ Icc 0 1 := by simp
    have ht1 : (1 : ℝ) ∈ Icc 0 1 := by simp
    have h0y : (0, y) ∈ Icc (0 : ℝ) 1 ×ˢ A := ⟨ht0, hy⟩
    have h1y : (1, y) ∈ Icc (0 : ℝ) 1 ×ˢ A := ⟨ht1, hy⟩
    let T := {z : ℂ // (criticalIter d (c (0, y)))^[n] z = g (0, y)}
    let f0 : ι → T := fun i => ⟨r i (0, y), hvalue i (0, y) h0y⟩
    have hb0 : Bijective f0 := hbij (0, y) h0y
    have hv1 : ∀ i, (criticalIter d (c (0, y)))^[n] (r i (1, y)) = g (0, y) := by
      intro i
      rw [← hcloop y hy, ← hgloop y hy]
      exact hvalue i (1, y) h1y
    let f1 : ι → T := fun i => ⟨r i (1, y), hv1 i⟩
    have hb1 : Bijective f1 :=
      iterate_marked_bijective hd n hcard (c (0, y)) (g (0, y)) (havoid (0, y) h0y)
        (fun i => r i (1, y)) hv1
        (fun i j he => (hbij (1, y) h1y).1 (Subtype.ext he))
    let e0 : ι ≃ T := Equiv.ofBijective f0 hb0
    let e1 : ι ≃ T := Equiv.ofBijective f1 hb1
    let π : Equiv.Perm ι := e1.trans e0.symm
    refine ⟨π, ?_⟩
    intro i z hz
    have heq : e0 (π i) = e1 i := e0.apply_symm_apply (e1 i)
    have hey : r i (1, y) = r₀ (π i) y := by
      have heq' : r (π i) (0, y) = r i (1, y) := congrArg Subtype.val heq
      rw [hstart (π i) y hy] at heq'
      exact heq'.symm
    have hc0 : ContinuousOn (fun z : Y => c (0, z)) A :=
      hc.comp (by fun_prop) (fun z hz => ⟨ht0, hz⟩)
    have hr1 : ContinuousOn (fun z : Y => r i (1, z)) A :=
      (hcont i).comp (by fun_prop) (fun z hz => ⟨ht1, hz⟩)
    have hvalue1 : ∀ v ∈ A, (criticalIter d (c (0, v)))^[n] (r i (1, v)) = g (0, v) := by
      intro v hv
      rw [← hcloop v hv, ← hgloop v hv]
      exact hvalue i (1, v) ⟨ht1, hv⟩
    exact moving_iterate_roots_eqOn hd n hA hc0 hr1 (hr₀ (π i))
      hvalue1 (hinit (π i)) (fun v hv => havoid (0, v) ⟨ht0, hv⟩) hy hey hz

end Moving

end GeneralMultibrot.PolynomialCovering
