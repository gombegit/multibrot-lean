/-
The homotopy-lifting argument below is a general-degree adaptation of
Kaarel Kurik, mandelbrot-mlc, MLC/Pseudo.lean, lift_sq and root_unique,
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
Apache-2.0; see the accompanying reference LICENSE.
-/
module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! # Nonzero complex d-th power coverings

For each positive natural degree d, the actual d-th power map on the
punctured complex plane is a covering with exactly d points in each fiber.
Continuous roots of a nonvanishing function agree on a preconnected domain
if they agree at one point. This replaces the quadratic-only root
selection in the pinned proof. -/

open Set Topology

namespace GeneralMultibrot.PowerCovering

/-- The actual map on the punctured complex plane. -/
def puncturedPowerMap (d : ℕ) (z : {z : ℂ // z ≠ 0}) :
    {z : ℂ // z ≠ 0} :=
  ⟨(z : ℂ) ^ d, pow_ne_zero d z.2⟩

theorem puncturedPowerMap_isCovering (d : ℕ) (hd : 0 < d) :
    IsCoveringMap (puncturedPowerMap d) :=
  isCoveringMap_npow (𝕜 := ℂ) d (Nat.cast_ne_zero.mpr hd.ne')

/-- Surjectivity is proved independently of any convention about whether a
covering map must be surjective. -/
theorem puncturedPowerMap_surjective (d : ℕ) (hd : 0 < d) :
    Function.Surjective (puncturedPowerMap d) := by
  intro w
  let b : ℂ := (w : ℂ) ^ ((d : ℂ)⁻¹)
  have hb : b ^ d = (w : ℂ) := Complex.cpow_nat_inv_pow _ hd.ne'
  have hb0 : b ≠ 0 := by
    intro hz
    exact w.2 (by simpa [hz, zero_pow hd.ne'] using hb.symm)
  exact ⟨⟨b, hb0⟩, Subtype.ext hb⟩

/-- Roots of 1 in the plane and the roots-of-unity subgroup are equivalent
as actual subtypes, with no multiplicity in the enumeration. -/
noncomputable def rootOneEquiv (d : ℕ) (hd : 0 < d) :
    rootsOfUnity d ℂ ≃ {z : ℂ // z ^ d = 1} := by
  letI : NeZero d := ⟨hd.ne'⟩
  exact (rootsOfUnityEquivNthRoots ℂ d).trans
    (Equiv.subtypeEquivRight (fun _ => Polynomial.mem_nthRoots hd))

/-- Dividing by a fixed d-th root of a nonzero value identifies the
actual fiber with the d-th roots of 1. -/
noncomputable def powerFiberEquivRootOne {d : ℕ} (hd : 0 < d)
    {w b : ℂ} (hw : w ≠ 0) (hb : b ^ d = w) :
    {z : ℂ // z ^ d = w} ≃ {ζ : ℂ // ζ ^ d = 1} := by
  have hb0 : b ≠ 0 := by
    intro hz
    exact hw (by simpa [hz, zero_pow hd.ne'] using hb.symm)
  refine
    { toFun := fun z => ⟨(z : ℂ) / b, by rw [div_pow, z.2, hb, div_self hw]⟩
      invFun := fun ζ => ⟨(ζ : ℂ) * b, by rw [mul_pow, ζ.2, hb, one_mul]⟩
      left_inv := fun z => Subtype.ext (div_mul_cancel₀ (z : ℂ) hb0)
      right_inv := fun ζ => Subtype.ext (mul_div_cancel_right₀ (ζ : ℂ) hb0) }

/-- An actual nonzero power fiber is equivalent to roots of unity, without
a choice of a varying branch on the punctured plane. The branch here is
only at the fixed value w. -/
noncomputable def powerFiberEquivRootsOfUnity (d : ℕ) (hd : 0 < d)
    (w : ℂ) (hw : w ≠ 0) : rootsOfUnity d ℂ ≃ {z : ℂ // z ^ d = w} :=
  (rootOneEquiv d hd).trans
    (powerFiberEquivRootOne hd hw (Complex.cpow_nat_inv_pow w hd.ne')).symm

theorem powerFiber_finite (d : ℕ) (hd : 0 < d) (w : ℂ) (hw : w ≠ 0) :
    {z : ℂ | z ^ d = w}.Finite := by
  let : NeZero d := ⟨hd.ne'⟩
  exact Set.finite_coe_iff.mp (Finite.of_equiv (rootsOfUnity d ℂ)
    (powerFiberEquivRootsOfUnity d hd w hw))

/-- Exactly d distinct complex roots, for every nonzero value w. -/
theorem powerFiber_natCard (d : ℕ) (hd : 0 < d) (w : ℂ) (hw : w ≠ 0) :
    Nat.card {z : ℂ // z ^ d = w} = d := by
  let : NeZero d := ⟨hd.ne'⟩
  exact (Nat.card_congr (powerFiberEquivRootsOfUnity d hd w hw).symm).trans
    (Complex.card_rootsOfUnity d)

/-- Exact degree d of the covering map, stated on its actual nested
subtype fiber, not merely on a set of polynomial roots counted with
multiplicity. -/
theorem puncturedPowerMap_fiber_natCard (d : ℕ) (hd : 0 < d)
    (w : {z : ℂ // z ≠ 0}) :
    Nat.card {z : {z : ℂ // z ≠ 0} // puncturedPowerMap d z = w} = d := by
  let e : {z : {z : ℂ // z ≠ 0} // puncturedPowerMap d z = w} ≃
      {z : ℂ // z ^ d = (w : ℂ)} :=
    { toFun := fun z => ⟨(z.1 : ℂ), congrArg Subtype.val z.2⟩
      invFun := fun z =>
        ⟨⟨z.1, fun hz => w.2 (by simpa [hz, zero_pow hd.ne'] using z.2.symm)⟩,
          Subtype.ext z.2⟩
      left_inv := fun z => Subtype.ext (Subtype.ext rfl)
      right_inv := fun z => Subtype.ext rfl }
  exact (Nat.card_congr e).trans (powerFiber_natCard d hd w w.2)

section ContinuousRoots

variable {Y : Type*} [TopologicalSpace Y]

/-- Two continuous d-th roots of the same nonvanishing function have
constant ratio on each preconnected domain, and that ratio is a d-th
root of unity. No choice of a global complex logarithm is made. -/
theorem root_ratio_eqOn {d : ℕ} (hd : 0 < d) {A : Set Y}
    (hA : IsPreconnected A) {f g : Y → ℂ}
    (hf : ContinuousOn f A) (hg : ContinuousOn g A)
    (hp : ∀ x ∈ A, f x ^ d = g x ^ d)
    (hg0 : ∀ x ∈ A, g x ≠ 0)
    {y : Y} (hy : y ∈ A) :
    ∀ x ∈ A, f x / g x = f y / g y := by
  have hmaps : MapsTo (fun x => f x / g x) A {z : ℂ | z ^ d = 1} := by
    intro x hx
    change (f x / g x) ^ d = 1
    rw [div_pow, hp x hx, div_self (pow_ne_zero _ (hg0 x hx))]
  exact fun x hx => hA.constant_of_mapsTo
    (powerFiber_finite d hd 1 one_ne_zero).isDiscrete
    (hf.div hg hg0) hmaps hx hy

/-- Equality of two continuous d-th roots at one point of a preconnected
domain forces equality everywhere on that domain. -/
theorem eq_of_npow_eq {d : ℕ} (hd : 0 < d) {A : Set Y}
    (hA : IsPreconnected A) {f g : Y → ℂ}
    (hf : ContinuousOn f A) (hg : ContinuousOn g A)
    (hp : ∀ x ∈ A, f x ^ d = g x ^ d)
    (hg0 : ∀ x ∈ A, g x ≠ 0)
    {y : Y} (hy : y ∈ A) (he : f y = g y) :
    EqOn f g A := by
  intro x hx
  have hratio := root_ratio_eqOn hd hA hf hg hp hg0 hy x hx
  rw [he, div_self (hg0 y hy)] at hratio
  exact (div_eq_one_iff_eq (hg0 x hx)).mp hratio

end ContinuousRoots


section Homotopy

variable {Y : Type*} [TopologicalSpace Y]

/-- The homotopy lifting property for positive d-th roots on a parameter
subset of an arbitrary topological space. A continuous nonvanishing
function over the whole time interval, together with a continuous
initial d-th root, has a continuous root over the homotopy. -/
theorem lift_npow {d : ℕ} (hd : 0 < d) {A : Set Y}
    {g : ℝ × Y → ℂ}
    (hg : ContinuousOn g (Icc 0 1 ×ˢ A))
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ A, g x ≠ 0)
    {r₀ : Y → ℂ} (hr : ContinuousOn r₀ A)
    (hr0 : ∀ z ∈ A, r₀ z ^ d = g (0, z)) :
    ∃ r : ℝ × Y → ℂ, ContinuousOn r (Icc 0 1 ×ˢ A) ∧
      (∀ x ∈ Icc 0 1 ×ˢ A, r x ^ d = g x) ∧
      ∀ z ∈ A, r (0, z) = r₀ z := by
  have cov := puncturedPowerMap_isCovering d hd
  have z0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  let H : C(unitInterval × A, {x : ℂ // x ≠ 0}) :=
    ⟨fun x => ⟨g (x.1.1, x.2.1), h0 _ ⟨x.1.2, x.2.2⟩⟩,
      Continuous.subtype_mk (hg.comp_continuous (by fun_prop) fun x => ⟨x.1.2, x.2.2⟩) _⟩
  have hrne : ∀ z ∈ A, r₀ z ≠ 0 := fun z hz h =>
    h0 (0, z) ⟨z0, hz⟩ (by rw [← hr0 z hz, h, zero_pow hd.ne'])
  let f : C(A, {x : ℂ // x ≠ 0}) :=
    ⟨fun a => ⟨r₀ a.1, hrne _ a.2⟩,
      Continuous.subtype_mk (hr.comp_continuous (by fun_prop) fun x => x.2) _⟩
  have H0 : ∀ a, H (0, a) = puncturedPowerMap d (f a) :=
    fun a => Subtype.ext (hr0 _ a.2).symm
  set L := cov.liftHomotopy H f H0
  have L1 := cov.liftHomotopy_lifts H f H0
  have L2 := cov.liftHomotopy_zero H f H0
  classical
  refine ⟨fun x => if h : x.1 ∈ Icc 0 1 ∧ x.2 ∈ A then
      (L (⟨x.1, h.1⟩, ⟨x.2, h.2⟩)).1 else 0, ?_, fun x hx => ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun x : (Icc (0 : ℝ) 1 ×ˢ A : Set (ℝ × Y)) =>
        (L (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)).1 := by fun_prop
    convert this with x
    simp only [Set.domRestrict_apply]
    rw [dite_eq_left (show x.1.1 ∈ Icc 0 1 ∧ x.1.2 ∈ A from x.2)]
  · have h1 := congrArg Subtype.val (congrFun L1 (⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩))
    simp only
    rw [dite_eq_left (show x.1 ∈ Icc 0 1 ∧ x.2 ∈ A from hx)]
    exact h1
  · have h1 := congrArg Subtype.val (L2 ⟨z, hz⟩)
    simp only
    rw [dite_eq_left (show (0 : ℝ) ∈ Icc 0 1 ∧ z ∈ A from ⟨z0, hz⟩)]
    exact h1

/-- Uniqueness of a degree-d homotopy lift on its actual domain, not on
arbitrary values used to extend the function outside that domain. -/
theorem lifted_root_unique {d : ℕ} (hd : 0 < d) {A : Set Y}
    {r r' : ℝ × Y → ℂ}
    (hr : ContinuousOn r (Icc 0 1 ×ˢ A))
    (hr' : ContinuousOn r' (Icc 0 1 ×ˢ A))
    (hp : ∀ x ∈ Icc 0 1 ×ˢ A, r x ^ d = r' x ^ d)
    (h0 : ∀ x ∈ Icc 0 1 ×ˢ A, r' x ≠ 0)
    (he : ∀ z ∈ A, r (0, z) = r' (0, z)) :
    EqOn r r' (Icc 0 1 ×ˢ A) := by
  intro x hx
  have hc : ∀ {q : ℝ × Y → ℂ}, ContinuousOn q (Icc 0 1 ×ˢ A) →
      ContinuousOn (fun t : ℝ => q (t, x.2)) (Icc 0 1) :=
    fun hq => hq.comp (by fun_prop) fun t ht => ⟨ht, hx.2⟩
  exact eq_of_npow_eq hd isPreconnected_Icc (hc hr) (hc hr')
    (fun t ht => hp (t, x.2) ⟨ht, hx.2⟩)
    (fun t ht => h0 (t, x.2) ⟨ht, hx.2⟩)
    (show (0 : ℝ) ∈ Icc 0 1 by simp) (he x.2 hx.2) hx.1

/-- At time 1 a continuous family of nonvanishing loops parametrized by
a preconnected set has a single common deck factor, which is a d-th
root of unity. The loops and initial roots need not be constant in the
parameter. This is the uniform d-sheet root-selection fact used in
marked ray and fan homotopies. -/
theorem lift_npow_loop_uniform_deck {d : ℕ} (hd : 0 < d)
    {A : Set Y} (hA : IsPreconnected A) {g : ℝ × Y → ℂ}
    (hg : ContinuousOn g (Icc 0 1 ×ˢ A))
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ A, g x ≠ 0)
    (hloop : ∀ z ∈ A, g (1, z) = g (0, z))
    {r₀ : Y → ℂ} (hr : ContinuousOn r₀ A)
    (hr0 : ∀ z ∈ A, r₀ z ^ d = g (0, z)) :
    ∃ r : ℝ × Y → ℂ, ContinuousOn r (Icc 0 1 ×ˢ A) ∧
      (∀ x ∈ Icc 0 1 ×ˢ A, r x ^ d = g x) ∧
      (∀ z ∈ A, r (0, z) = r₀ z) ∧
      ∃ ζ : ℂ, ζ ^ d = 1 ∧ ∀ z ∈ A, r (1, z) = ζ * r₀ z := by
  obtain ⟨r, hr', hp, hinit⟩ := lift_npow hd hg h0 hr hr0
  refine ⟨r, hr', hp, hinit, ?_⟩
  have ht0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  have ht1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  have hne : ∀ z ∈ A, r (0, z) ≠ 0 := fun z hz h =>
    h0 (0, z) ⟨ht0, hz⟩ (by rw [← hp (0, z) ⟨ht0, hz⟩, h, zero_pow hd.ne'])
  have hends : ∀ z ∈ A, r (1, z) ^ d = r (0, z) ^ d := by
    intro z hz
    rw [hp (1, z) ⟨ht1, hz⟩, hp (0, z) ⟨ht0, hz⟩, hloop z hz]
  rcases A.eq_empty_or_nonempty with hE | ⟨y, hy⟩
  · exact ⟨1, one_pow d, fun z hz => by rw [hE] at hz; exact hz.elim⟩
  · let ζ := r (1, y) / r (0, y)
    have hζ : ζ ^ d = 1 := by
      dsimp [ζ]
      rw [div_pow, hends y hy, div_self (pow_ne_zero d (hne y hy))]
    refine ⟨ζ, hζ, ?_⟩
    have hc0 : ContinuousOn (fun z : Y => r (0, z)) A :=
      hr'.comp (by fun_prop) (fun z hz => ⟨ht0, hz⟩)
    have hc1 : ContinuousOn (fun z : Y => r (1, z)) A :=
      hr'.comp (by fun_prop) (fun z hz => ⟨ht1, hz⟩)
    intro z hz
    have he : r (1, z) / r (0, z) = ζ :=
      root_ratio_eqOn hd hA hc1 hc0 hends hne hy z hz
    have he' : r (1, z) = ζ * r (0, z) := (div_eq_iff (hne z hz)).mp he
    rwa [hinit z hz] at he'

omit [TopologicalSpace Y] in
/-- A common deck factor is unique whenever the parameter family is
nonempty and the chosen initial root is nonzero. -/
theorem deck_factor_unique {A : Set Y} (hA : A.Nonempty)
    {r₀ r₁ : Y → ℂ} (h0 : ∀ z ∈ A, r₀ z ≠ 0)
    {ζ ξ : ℂ} (hζ : ∀ z ∈ A, r₁ z = ζ * r₀ z)
    (hξ : ∀ z ∈ A, r₁ z = ξ * r₀ z) :
    ζ = ξ := by
  obtain ⟨z, hz⟩ := hA
  exact mul_right_cancel₀ (h0 z hz) ((hζ z hz).symm.trans (hξ z hz))

end Homotopy


/-! # Explicit loop monodromy

For the actual complex circle with integer winding k, the lift starting
at b is explicit; its endpoint is b multiplied by the k-th power of the
primitive d-th root of unity. It closes if and only if d divides k.
This verifies the degree of the angular return, not just cardinality of
an arbitrary fiber. -/

/-- Loop rotating the nonzero value w exactly k turns. -/
noncomputable def windingLoop (w : ℂ) (k : ℤ) (t : ℝ) : ℂ :=
  w * Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ))

/-- Its degree-d power lift from the chosen d-th root b. -/
noncomputable def windingLift (d : ℕ) (b : ℂ) (k : ℤ) (t : ℝ) : ℂ :=
  b * Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ)) * (t : ℂ))

@[simp] theorem windingLoop_zero (w : ℂ) (k : ℤ) : windingLoop w k 0 = w := by
  simp [windingLoop]

@[simp] theorem windingLoop_one (w : ℂ) (k : ℤ) : windingLoop w k 1 = w := by
  simp [windingLoop]

@[simp] theorem windingLift_zero (d : ℕ) (b : ℂ) (k : ℤ) :
    windingLift d b k 0 = b := by
  simp [windingLift]

theorem windingLift_continuous (d : ℕ) (b : ℂ) (k : ℤ) :
    Continuous (windingLift d b k) := by
  unfold windingLift
  fun_prop

theorem windingLift_ne_zero (d : ℕ) {b : ℂ} (hb : b ≠ 0) (k : ℤ) (t : ℝ) :
    windingLift d b k t ≠ 0 :=
  mul_ne_zero hb (Complex.exp_ne_zero _)

theorem windingLift_pow (d : ℕ) (hd : 0 < d) (b : ℂ) (k : ℤ) (t : ℝ) :
    windingLift d b k t ^ d = windingLoop (b ^ d) k t := by
  unfold windingLift windingLoop
  rw [mul_pow, ← Complex.exp_nat_mul]
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have harg : (d : ℂ) * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ)) * (t : ℂ)) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ) := by
    field_simp
  rw [harg]

/-- Exact deck transformation after k integer windings. -/
theorem windingLift_one (d : ℕ) (b : ℂ) (k : ℤ) :
    windingLift d b k 1 =
      b * Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ)) ^ k := by
  simp [windingLift, Complex.exp_int_mul]

/-- The lifted loop closes at its starting point exactly when d divides k,
including negative windings. -/
theorem windingLift_closed_iff (d : ℕ) (hd : 0 < d) {b : ℂ} (hb : b ≠ 0) (k : ℤ) :
    windingLift d b k 1 = windingLift d b k 0 ↔ (d : ℤ) ∣ k := by
  rw [windingLift_one, windingLift_zero]
  have hprim := Complex.isPrimitiveRoot_exp d hd.ne'
  constructor
  · intro h
    have he : b * Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ)) ^ k =
        b * 1 := by simpa using h
    exact (hprim.zpow_eq_one_iff_dvd k).mp (mul_left_cancel₀ hb he)
  · intro h
    rw [(hprim.zpow_eq_one_iff_dvd k).mpr h, mul_one]

/-- Every continuous lift of the same winding loop with the prescribed
initial root coincides with the explicit winding lift on [0,1]. -/
theorem windingLift_unique (d : ℕ) (hd : 0 < d) {b : ℂ} (hb : b ≠ 0) (k : ℤ)
    {r : ℝ → ℂ} (hr : ContinuousOn r (Icc 0 1))
    (hp : ∀ t ∈ Icc 0 1, r t ^ d = windingLoop (b ^ d) k t)
    (hstart : r 0 = b) :
    EqOn r (windingLift d b k) (Icc 0 1) := by
  exact eq_of_npow_eq hd isPreconnected_Icc hr (windingLift_continuous d b k).continuousOn
    (fun t ht => (hp t ht).trans (windingLift_pow d hd b k t).symm)
    (fun t _ => windingLift_ne_zero d hb k t)
    (show (0 : ℝ) ∈ Icc 0 1 by simp) (by simpa using hstart)

end GeneralMultibrot.PowerCovering
