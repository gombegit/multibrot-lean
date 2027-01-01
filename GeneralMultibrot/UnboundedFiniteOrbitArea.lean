/-
Private GeneralMultibrot research development.
Adapted from Kaarel Kurik's quadratic MLC formalization,
MLC/FiniteOrbit.lean, pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
Original source distributed under Apache License 2.0. License text
retained in ported/LICENSE-Kurik-Apache-2.0.
Changes: extract finite-case geometric argument, adapt polynomial
degree to arbitrary integer d≥2, substitute checked actual analytic
and covering facts. No claims of independent authorship for adapted
proofs. Classical cusp uniformization and Gauss-Bonnet remain explicit
inputs until separately kernel-checked.
-/
module
public import GeneralMultibrot.UnboundedCenterOmission
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import GeneralMultibrot.PolynomialCovering
public import Aesop

@[expose] public section

noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped UpperHalfPlane Real ComplexConjugate ENNReal
namespace GeneralMultibrot.UnboundedFiniteOrbitArea

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
open GeneralMultibrot.PolynomialCovering

class DynamicsDegree where
  val : ℕ
  two_le : 2≤val

variable [D : DynamicsDegree]

abbrev f (c : ℂ) : ℂ→ℂ := criticalIter D.val c

lemma exists_local_inverse {f : ℂ → ℂ} {a b d : ℂ} (hf : AnalyticAt ℂ f a) (hb : f a = b)
    (hd : HasDerivAt f d a) (hd0 : d ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g b ∧ g b = a ∧ HasDerivAt g d⁻¹ b ∧
      (∀ᶠ x in 𝓝 a, g (f x) = x) ∧ ∀ᶠ y in 𝓝 b, f (g y) = y := by
  subst hb
  have h0 : deriv f a ≠ 0 := by rwa [hd.deriv]
  have hs := hf.hasStrictDerivAt
  have hl := (hs.hasStrictFDerivAt_equiv h0).eventually_left_inverse
  have hr := (hs.hasStrictFDerivAt_equiv h0).eventually_right_inverse
  have h3 := (hs.to_localInverse h0).hasDerivAt
  have h4 : (deriv f a)⁻¹ = d⁻¹ := by rw [hd.deriv]
  exact ⟨_, hf.analyticAt_localInverse h0, hl.self_of_nhds, h4 ▸ h3, hl, hr⟩

section

/-! ## Holomorphic functions on the upper half-plane -/

/-- Holomorphic functions on `ℍ`. -/
def Hol (f : ℍ → ℂ) : Prop := ∀ z : ℍ, DifferentiableAt ℂ (f ∘ UpperHalfPlane.ofComplex) z

/-- The complex derivative of a function on `ℍ`. -/
noncomputable def dh (f : ℍ → ℂ) (z : ℍ) : ℂ := deriv (f ∘ UpperHalfPlane.ofComplex) z

/-- A map `ℍ → ℍ` as a function with values in `ℂ`. -/
def up (F : ℍ → ℍ) : ℍ → ℂ := fun z => (F z : ℂ)

@[simp] lemma up_apply (F : ℍ → ℍ) (z : ℍ) : up F z = (F z : ℂ) := rfl

lemma Hol.hd {f : ℍ → ℂ} (h : Hol f) (z : ℍ) :
    HasDerivAt (f ∘ UpperHalfPlane.ofComplex) (dh f z) z := (h z).hasDerivAt

lemma Hol.continuous {f : ℍ → ℂ} (h : Hol f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z
  have h1 : ContinuousAt (f ∘ UpperHalfPlane.ofComplex) z := (h z).continuousAt
  have h2 := ContinuousAt.comp (f := fun z : ℍ => (z : ℂ)) (x := z) h1
    UpperHalfPlane.continuous_coe.continuousAt
  exact h2.congr (Eventually.of_forall fun x => by simp)

lemma eventually_coe {z : ℍ} {p : ℂ → Prop} (h : ∀ᶠ w : ℍ in 𝓝 z, p (w : ℂ)) : ∀ᶠ w in 𝓝 (z : ℂ), p w := by
  have := UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z
  rw [← this]; exact Filter.eventually_map.2 h

lemma hol_of {g : ℂ → ℂ} {f : ℍ → ℂ} (hg : ∀ z : ℍ, DifferentiableAt ℂ g z) (h : ∀ z : ℍ, f z = g z) :
    Hol f := fun z => (hg z).congr_of_eventuallyEq <| eventually_coe <| Eventually.of_forall fun w => by
      simp [h]

lemma hd_of {g : ℂ → ℂ} {f : ℍ → ℂ} {d : ℂ} {z : ℍ} (hg : HasDerivAt g d z) (h : ∀ z : ℍ, f z = g z) :
    HasDerivAt (f ∘ UpperHalfPlane.ofComplex) d z :=
  hg.congr_of_eventuallyEq <| eventually_coe <| Eventually.of_forall fun w => by simp [h]

lemma hd_comp {f : ℍ → ℂ} {F : ℍ → ℍ} (hf : Hol f) (hF : Hol (up F)) (z : ℍ) :
    HasDerivAt ((f ∘ F) ∘ UpperHalfPlane.ofComplex) (dh f (F z) * dh (up F) z) z := by
  have h1 := hf.hd (F z)
  have h2 := hF.hd z
  have h3 : (up F ∘ UpperHalfPlane.ofComplex) (z : ℂ) = (F z : ℂ) := by simp
  rw [← h3] at h1
  refine (h1.comp (z : ℂ) h2).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp

lemma Hol.comp {f : ℍ → ℂ} {F : ℍ → ℍ} (hf : Hol f) (hF : Hol (up F)) : Hol (f ∘ F) :=
  fun z => (hd_comp hf hF z).differentiableAt

lemma Hol.up_comp {G F : ℍ → ℍ} (hG : Hol (up G)) (hF : Hol (up F)) : Hol (up (G ∘ F)) :=
  Hol.comp (f := up G) hG hF

lemma dh_comp {f : ℍ → ℂ} {F : ℍ → ℍ} (hf : Hol f) (hF : Hol (up F)) (z : ℍ) :
    dh (f ∘ F) z = dh f (F z) * dh (up F) z := (hd_comp hf hF z).deriv

lemma Hol.post {f : ℍ → ℂ} (hf : Hol f) {g : ℂ → ℂ} (hg : ∀ z, DifferentiableAt ℂ g (f z)) :
    Hol (g ∘ f) := fun z => by
  have : DifferentiableAt ℂ g ((f ∘ UpperHalfPlane.ofComplex) (z : ℂ)) := by simpa using hg z
  exact this.comp (z : ℂ) (hf z)

lemma dh_post {f : ℍ → ℂ} (hf : Hol f) {g : ℂ → ℂ} {z : ℍ} (hg : DifferentiableAt ℂ g (f z)) :
    dh (g ∘ f) z = deriv g (f z) * dh f z := by
  have h : DifferentiableAt ℂ g ((f ∘ UpperHalfPlane.ofComplex) (z : ℂ)) := by simpa using hg
  have := h.hasDerivAt.comp (z : ℂ) (hf.hd z)
  have e : (g ∘ f) ∘ UpperHalfPlane.ofComplex = g ∘ (f ∘ UpperHalfPlane.ofComplex) := rfl
  rw [dh, e, this.deriv]; simp

lemma hol_coe : Hol (up id) := hol_of (g := id) (fun _ => differentiableAt_id) fun _ => rfl

lemma dh_id (z : ℍ) : dh (up id) z = 1 := (hd_of (g := id) (hasDerivAt_id _) fun _ => rfl).deriv

lemma Hol.upc {F : ℍ → ℍ} (h : Hol (up F)) : Continuous F :=
  UpperHalfPlane.isEmbedding_coe.continuous_iff.2 h.continuous

/-- The identity theorem on `ℍ`. -/
lemma Hol.eq_of_eventuallyEq {f g : ℍ → ℂ} (hf : Hol f) (hg : Hol g) {z₀ : ℍ} (h : ∀ᶠ z in 𝓝 z₀, f z = g z) :
    f = g := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have a : ∀ {f : ℍ → ℂ}, Hol f → AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} := by
    intro f hf
    exact (DifferentiableOn.analyticOnNhd (fun z hz => (hf ⟨z, hz⟩).differentiableWithinAt) hU)
  have := (a hf).eqOn_of_preconnected_of_eventuallyEq (a hg)
    (convex_halfSpace_im_gt 0).isPreconnected z₀.im_pos
    (eventually_coe (h.mono fun w hw => by simpa using hw))
  funext z
  simpa using this z.im_pos

/-! ## Schwarz-Pick -/

/-- The disk chart centred at `a`, on the disk. -/
noncomputable def cay (a : ℍ) (u : ℂ) : ℂ := (a - conj (a : ℂ) * u) / (1 - u)

lemma one_sub_ne {u : ℂ} (hu : ‖u‖ < 1) : (1 - u) ≠ 0 := fun h => by
  rw [← sub_eq_zero.1 h] at hu; simp at hu

lemma cay_im (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : 0 < (cay a u).im := by
  have h1 := one_sub_ne hu
  have h2 : (cay a u).im = a.im * (1 - ‖u‖ ^ 2) / normSq (1 - u) := by
    rw [cay, Complex.div_im, Complex.sq_norm, normSq_apply, normSq_apply]
    have : (1 - u).re * (1 - u).re + (1 - u).im * (1 - u).im ≠ 0 := by
      rw [← normSq_apply]; exact (normSq_pos.2 h1).ne'
    simp only [sub_re, one_re, sub_im, one_im, zero_sub, mul_neg, neg_mul, neg_neg, mul_im, conj_re,
      conj_im, mul_re, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at this ⊢
    field_simp
    ring
  rw [h2]
  have : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
  exact div_pos (mul_pos a.im_pos (by linarith)) (normSq_pos.2 h1)

lemma conj_sub_ne (z a : ℍ) : (z : ℂ) - conj (a : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith [z.im_pos, a.im_pos]

/-- The inverse chart. -/
noncomputable def ycay (a z : ℍ) : ℂ := (z - a) / (z - conj (a : ℂ))

lemma norm_ycay (a z : ℍ) : ‖ycay a z‖ = Real.tanh (dist z a / 2) := by
  rw [UpperHalfPlane.tanh_half_dist, ycay, norm_div, dist_eq_norm, dist_eq_norm]

lemma norm_ycay_lt (a z : ℍ) : ‖ycay a z‖ < 1 := by
  rw [norm_ycay]; exact Real.tanh_lt_one _

lemma cay_ycay (a z : ℍ) : cay a (ycay a z) = z := by
  have h1 := conj_sub_ne z a
  have h2 := one_sub_ne (norm_ycay_lt a z)
  rw [cay, div_eq_iff h2, ycay]
  field_simp
  ring

lemma ycay_self (a : ℍ) : ycay a a = 0 := by simp [ycay]

/-- `F` in the disk charts at `a` and `F a`. -/
noncomputable def dF (F : ℍ → ℍ) (a : ℍ) (u : ℂ) : ℂ := ycay (F a) (F (UpperHalfPlane.ofComplex (cay a u)))

lemma hd_cay (a : ℍ) : HasDerivAt (cay a) (2 * I * a.im) 0 := by
  have h1 : HasDerivAt (fun u : ℂ => (a : ℂ) - conj (a : ℂ) * u) (-(conj (a : ℂ))) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (conj (a : ℂ))).const_sub (a : ℂ)
  have h2 : HasDerivAt (fun u : ℂ => 1 - u) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
  have h3 := h1.div h2 (by simp)
  convert h3 using 1
  · rfl
  · apply Complex.ext <;> simp
    ring

lemma diff_cay (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : DifferentiableAt ℂ (cay a) u := by
  have := one_sub_ne hu
  unfold cay; fun_prop (disch := assumption)

lemma cay_zero (a : ℍ) : cay a 0 = a := by simp [cay]

lemma hd_ycay (b : ℍ) (z : ℍ) : HasDerivAt (fun w : ℂ => (w - b) / (w - conj (b : ℂ)))
    (2 * I * b.im / (z - conj (b : ℂ)) ^ 2) z := by
  have h1 := conj_sub_ne z b
  have h := ((hasDerivAt_id (z : ℂ)).sub_const (b : ℂ)).div ((hasDerivAt_id (z : ℂ)).sub_const (conj (b : ℂ))) h1
  have e : 1 * (id (z : ℂ) - conj (b : ℂ)) - (id (z : ℂ) - b) * 1 = 2 * I * b.im := by
    simp only [id]
    apply Complex.ext <;> simp <;> ring
  convert h using 1
  · rfl
  · rw [e]; rfl

lemma hd_dF {F : ℍ → ℍ} (hF : Hol (up F)) (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : DifferentiableAt ℂ (dF F a) u := by
  have h1 := cay_im a hu
  have h2 := hF ⟨cay a u, h1⟩
  have h3 := h2.comp u (diff_cay a hu)
  have h4 := (hd_ycay (F a) (F ⟨cay a u, h1⟩)).differentiableAt
  have h5 : ((up F ∘ UpperHalfPlane.ofComplex) ∘ cay a) u = (F ⟨cay a u, h1⟩ : ℂ) := by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos h1]
  rw [← h5] at h4
  exact h4.comp u h3

lemma dF_zero (F : ℍ → ℍ) (a : ℍ) : dF F a 0 = 0 := by simp [dF, cay_zero, ycay_self]

lemma dF_maps (F : ℍ → ℍ) (a : ℍ) : MapsTo (dF F a) (ball 0 1) (closedBall 0 1) := fun u _ => by
  rw [mem_closedBall_zero_iff]; exact (norm_ycay_lt _ _).le

lemma tanh_lt {x y : ℝ} (h : x < y) : Real.tanh x < Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
  have := Real.sinh_pos_iff.2 (sub_pos.2 h)
  rw [Real.sinh_sub] at this
  linarith

lemma le_of_tanh_le {x y : ℝ} (h : Real.tanh x ≤ Real.tanh y) : x ≤ y := by
  by_contra hc
  exact absurd (tanh_lt (not_le.1 hc)) (not_lt.2 h)

theorem schwarz_pick {F : ℍ → ℍ} (hF : Hol (up F)) (z a : ℍ) : dist (F z) (F a) ≤ dist z a := by
  have h := norm_le_norm_of_mapsTo_ball (f := dF F a) (z := ycay a z)
    (fun u hu => (hd_dF hF a (by simpa using hu)).differentiableWithinAt) (dF_maps F a) (dF_zero F a)
    (norm_ycay_lt a z)
  rw [dF, cay_ycay, UpperHalfPlane.ofComplex_apply, norm_ycay, norm_ycay] at h
  linarith [le_of_tanh_le h]

theorem sp_deriv {F : ℍ → ℍ} (hF : Hol (up F)) (a : ℍ) : ‖dh (up F) a‖ * a.im ≤ (F a).im := by
  have h := norm_deriv_le_one_of_mapsTo_ball (f := dF F a) (c := 0) (R := 1)
    (fun u hu => (hd_dF hF a (by simpa using hu)).differentiableWithinAt)
    (by rw [dF_zero]; exact dF_maps F a) one_pos
  have h2 : HasDerivAt (dF F a) (2 * I * (F a).im / ((F a : ℂ) - conj (F a : ℂ)) ^ 2 *
      (dh (up F) a * (2 * I * a.im))) 0 := by
    have e1 := hF.hd a
    rw [← cay_zero a] at e1
    have e2 := e1.comp (0 : ℂ) (hd_cay a)
    have e3 := hd_ycay (F a) (F a)
    have e4 : ((up F ∘ UpperHalfPlane.ofComplex) ∘ cay a) 0 = (F a : ℂ) := by simp [cay_zero]
    rw [← e4] at e3
    convert e3.comp (0 : ℂ) e2 using 1
    · funext u; simp only [Function.comp_apply, dF, ycay, up_apply, cay_zero, UpperHalfPlane.ofComplex_apply]
    · rw [e4]
  rw [h2.deriv] at h
  have e : (F a : ℂ) - conj (F a : ℂ) = 2 * I * (F a).im := by
    apply Complex.ext <;> simp <;> ring
  have hb : (0 : ℝ) < (F a).im := (F a).im_pos
  have hb' : ((F a).im : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have e2 : 2 * I * (F a).im / ((F a : ℂ) - conj (F a : ℂ)) ^ 2 * (dh (up F) a * (2 * I * a.im))
      = dh (up F) a * a.im / (F a).im := by
    rw [e]; field_simp
  rw [e2, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb.le,
    Real.norm_of_nonneg a.im_pos.le, div_le_one hb] at h
  exact h

/-- Growth of functions with positive real part (Schwarz-Pick into the right half-plane). -/
theorem growth_re {V : ℍ → ℂ} (hV : Hol V) (h0 : ∀ z, 0 ≤ (V z).re) (z w : ℍ) :
    ‖V z‖ ≤ Real.exp (dist z w) * ‖V w‖ := by
  have key : ∀ ε : ℝ, 0 < ε → ‖V z + ε‖ ≤ Real.exp (dist z w) * ‖V w + ε‖ := by
    intro ε hε
    have hp : ∀ z, 0 < (I * (V z + ε)).im := fun z => by
      simp only [mul_im, I_re, zero_mul, I_im, one_mul, zero_add, add_re, ofReal_re]; linarith [h0 z]
    set F : ℍ → ℍ := fun z => ⟨I * (V z + ε), hp z⟩
    have hF : Hol (up F) := hV.post (g := fun v => I * (v + ε)) fun z => by fun_prop
    -- `|p| ≤ e^d |q|`: invert if necessary
    have hd := schwarz_pick hF z w
    have hn : ∀ z, ‖(F z : ℂ)‖ = ‖V z + ε‖ := fun z => by simp [F]
    rw [← hn, ← hn]
    set p := F z; set q := F w
    -- compare with `-1/·`, which is an isometry, through `cosh`
    have h1 := UpperHalfPlane.dist_coe_le p q
    have h2 : ‖(p : ℂ)‖ ≤ dist (p : ℂ) q + ‖(q : ℂ)‖ := by
      rw [dist_eq_norm]; simpa using norm_add_le ((p : ℂ) - q) q
    have h3 : q.im ≤ ‖(q : ℂ)‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h4 : 1 ≤ Real.exp (dist p q) := Real.one_le_exp dist_nonneg
    calc ‖(p : ℂ)‖ ≤ q.im * (Real.exp (dist p q) - 1) + ‖(q : ℂ)‖ := by linarith
      _ ≤ ‖(q : ℂ)‖ * (Real.exp (dist p q) - 1) + ‖(q : ℂ)‖ := by gcongr
      _ = Real.exp (dist p q) * ‖(q : ℂ)‖ := by ring
      _ ≤ _ := by gcongr
  have l1 : Tendsto (fun ε : ℝ => ‖V z + ε‖) (𝓝[>] 0) (𝓝 ‖V z‖) := by
    have : Continuous fun ε : ℝ => ‖V z + ε‖ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun ε : ℝ => Real.exp (dist z w) * ‖V w + ε‖) (𝓝[>] 0) (𝓝 (Real.exp (dist z w) * ‖V w‖)) := by
    have : Continuous fun ε : ℝ => Real.exp (dist z w) * ‖V w + ε‖ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto l1 l2 (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

end

section

/-! ## Coverings of plane domains by `ℍ` -/

/-- `p : ℍ → Y` is a holomorphic covering, that is, a universal covering of `Y`. -/
structure Cov (Y : Set ℂ) (p : ℍ → ℂ) : Prop where
  hol : Hol p
  cov : IsCoveringMapOn p Y
  maps : ∀ z, p z ∈ Y
  surj : ∀ y ∈ Y, ∃ z, p z = y

lemma dh_ne_of_injOn {q : ℍ → ℂ} (hq : Hol q) {z : ℍ} {U : Set ℍ} (hU : U ∈ 𝓝 z) (hi : InjOn q U) :
    dh q z ≠ 0 := by
  obtain ⟨O, hOU, hO, hz⟩ := _root_.mem_nhds_iff.1 hU
  have h1 : IsOpen ((↑) '' O : Set ℂ) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap O hO
  refine ProperExterior.deriv_ne_zero_of_injOn h1 (F := q ∘ UpperHalfPlane.ofComplex) ?_ ?_ ⟨z, hz, rfl⟩
  · rintro _ ⟨w, _, rfl⟩; exact (hq w).differentiableWithinAt
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] at h
    rw [hi (hOU hw) (hOU hw') h]

lemma Cov.dh_ne {Y : Set ℂ} {p : ℍ → ℂ} (h : Cov Y p) (z : ℍ) : dh p z ≠ 0 := by
  obtain ⟨e, he, heq⟩ := h.cov.isLocalHomeomorphOn z (h.maps z)
  exact dh_ne_of_injOn h.hol (e.open_source.mem_nhds he) (heq ▸ e.injOn)

lemma hol_of_lift {F : ℍ → ℍ} (hF : Continuous F) {q g : ℍ → ℂ} (hq : Hol q) (hq' : ∀ z, dh q z ≠ 0)
    (hg : Hol g) (h : ∀ z, q (F z) = g z) : Hol (up F) := fun z => by
  have h1 := hq.hd (F z)
  have h3 : (up F ∘ UpperHalfPlane.ofComplex) (z : ℂ) = (F z : ℂ) := by simp
  rw [← h3] at h1
  refine (HasDerivAt.of_comp_left ?_ h1 (hg.hd z) (hq' _) ?_).differentiableAt
  · have h2 : ContinuousAt UpperHalfPlane.ofComplex (z : ℂ) :=
      (UpperHalfPlane.mdifferentiableAt_ofComplex z.im_pos).continuousAt
    exact ((UpperHalfPlane.continuous_coe.comp hF).continuousAt).comp h2
  · exact Eventually.of_forall fun w => by simp [h]

lemma hol_of_lift' {F : ℍ → ℂ} (hF : Continuous F) {q : ℂ → ℂ} {g : ℍ → ℂ} (hq : Differentiable ℂ q)
    (hq' : ∀ z, deriv q (F z) ≠ 0) (hg : Hol g) (h : ∀ z, q (F z) = g z) : Hol F := fun z => by
  have h1 := (hq (F z)).hasDerivAt
  have h3 : (F ∘ UpperHalfPlane.ofComplex) (z : ℂ) = F z := by simp
  have h4 := hq' z
  rw [← h3] at h1 h4
  refine (HasDerivAt.of_comp_left ?_ h1 (hg.hd z) h4 ?_).differentiableAt
  · have h2 : ContinuousAt UpperHalfPlane.ofComplex (z : ℂ) :=
      (UpperHalfPlane.mdifferentiableAt_ofComplex z.im_pos).continuousAt
    exact hF.continuousAt.comp h2
  · exact Eventually.of_forall fun w => by simp [h]

/-- Lifting through a covering. -/
lemma Cov.lift {Y : Set ℂ} {p : ℍ → ℂ} (h : Cov Y p) {g : ℍ → ℂ} (hg : Hol g) (hgY : ∀ z, g z ∈ Y)
    {a b : ℍ} (hab : p b = g a) : ∃ F : ℍ → ℍ, Hol (up F) ∧ (∀ z, p (F z) = g z) ∧ F a = b := by
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := h.cov.existsUnique_continuousMap_lifts (⟨g, hg.continuous⟩ : C(ℍ, ℂ))
    (a₀ := a) (e₀ := b) hab hgY
  have h3 : ∀ z, p (F z) = g z := fun z => congrFun h2 z
  exact ⟨F, hol_of_lift F.continuous h.hol h.dh_ne hg h3, h3, h1⟩

lemma injOn_nhds_of_dh_ne {q : ℍ → ℂ} (hq : Hol q) {b : ℍ} (h : dh q b ≠ 0) :
    ∃ U ∈ 𝓝 b, InjOn q U := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h1 : AnalyticAt ℂ (q ∘ UpperHalfPlane.ofComplex) b :=
    (DifferentiableOn.analyticOnNhd (fun z hz => (hq ⟨z, hz⟩).differentiableWithinAt) hU) _ b.im_pos
  have h2 : HasStrictDerivAt (q ∘ UpperHalfPlane.ofComplex) (dh q b) b := h1.hasStrictDerivAt
  have h3 := h2.hasStrictFDerivAt_equiv h
  set e := h3.toOpenPartialHomeomorph _
  refine ⟨(↑) ⁻¹' e.source, UpperHalfPlane.continuous_coe.continuousAt.preimage_mem_nhds
    (e.open_source.mem_nhds h3.mem_toOpenPartialHomeomorph_source), fun x hx y hy hxy => ?_⟩
  have : (x : ℂ) = y := e.injOn hx hy (by
    change (q ∘ UpperHalfPlane.ofComplex) x = (q ∘ UpperHalfPlane.ofComplex) y; simpa using hxy)
  exact UpperHalfPlane.ext this

/-- Two solutions of `Q ∘ I = p` that agree at a point agree near it. -/
lemma lift_unique_near {Q p : ℍ → ℂ} (hQ : Hol Q) {z₀ : ℍ} (hp' : dh p z₀ ≠ 0)
    {I J : ℍ → ℍ} (hI : Hol (up I)) (hJ : ContinuousAt J z₀) (h1 : ∀ z, Q (I z) = p z)
    (h2 : ∀ᶠ z in 𝓝 z₀, Q (J z) = p z) (h0 : I z₀ = J z₀) : ∀ᶠ z in 𝓝 z₀, I z = J z := by
  have e : Q ∘ I = p := funext h1
  have h3 : dh Q (I z₀) ≠ 0 := fun h => hp' (by rw [← e, dh_comp hQ hI, h, zero_mul])
  obtain ⟨U, hU, hUi⟩ := injOn_nhds_of_dh_ne hQ h3
  filter_upwards [h2, hI.upc.continuousAt.preimage_mem_nhds hU, hJ.preimage_mem_nhds (h0 ▸ hU)] with z e1 e2 e3
  exact hUi e2 e3 ((h1 z).trans e1.symm)

lemma lift_unique {Q p : ℍ → ℂ} (hQ : Hol Q) {z₀ : ℍ} (hp' : dh p z₀ ≠ 0) {I J : ℍ → ℍ} (hI : Hol (up I))
    (hJ : Hol (up J)) (h1 : ∀ z, Q (I z) = p z) (h2 : ∀ z, Q (J z) = p z) (h0 : I z₀ = J z₀) : I = J := by
  have := Hol.eq_of_eventuallyEq hI hJ ((lift_unique_near hQ hp' hI hJ.upc.continuousAt h1
    (Eventually.of_forall h2) h0).mono fun z hz => congrArg _ hz)
  funext z; exact UpperHalfPlane.ext (congrFun this z)

/-- The deck-type map between two coverings of the same domain, with its inverse; both are isometries. -/
lemma Cov.exists_iso {Y : Set ℂ} {p p' : ℍ → ℂ} (h : Cov Y p) (h' : Cov Y p') {a b : ℍ} (hab : p' b = p a) :
    ∃ g k : ℍ → ℍ, Hol (up g) ∧ Hol (up k) ∧ (∀ z, p' (g z) = p z) ∧ (∀ z, p (k z) = p' z) ∧ g a = b ∧
      (∀ z, k (g z) = z) ∧ (∀ z, g (k z) = z) ∧ (∀ z w, dist (g z) (g w) = dist z w) ∧
      ∀ z w, dist (k z) (k w) = dist z w := by
  obtain ⟨g, hg, hg1, hg2⟩ := h'.lift h.hol h.maps hab
  obtain ⟨k, hk, hk1, hk2⟩ := h.lift h'.hol h'.maps hab.symm
  have h1 : ∀ z, k (g z) = z := congrFun (lift_unique h.hol (h.dh_ne a) (hk.up_comp hg) hol_coe
    (fun z => by simp [hk1, hg1]) (fun z => rfl) (by simp [hg2, hk2]))
  have h2 : ∀ z, g (k z) = z := congrFun (lift_unique h'.hol (h'.dh_ne b) (hg.up_comp hk) hol_coe
    (fun z => by simp [hk1, hg1]) (fun z => rfl) (by simp [hg2, hk2]))
  refine ⟨g, k, hg, hk, hg1, hk1, hg2, h1, h2, fun z w => le_antisymm (schwarz_pick hg z w) ?_,
    fun z w => le_antisymm (schwarz_pick hk z w) ?_⟩
  · have := schwarz_pick hk (g z) (g w); rwa [h1, h1] at this
  · have := schwarz_pick hg (k z) (k w); rwa [h2, h2] at this

lemma differentiable_f (c : ℂ) : Differentiable ℂ (f c) := differentiable_criticalIter _ _

lemma hasDerivAt_f (c z : ℂ) : HasDerivAt (f c) ((D.val:ℂ)*z^(D.val-1)) z :=
  hasDerivAt_criticalIter _ _ _

lemma isCoveringMapOn_f (c : ℂ) : IsCoveringMapOn (f c) {c}ᶜ :=
  criticalIter_isCoveringMapOn D.val (by have := D.two_le;omega) c

/-- Inverse lifts of order `1`. -/
lemma Cov.invLift_one {Y : Set ℂ} {p : ℍ → ℂ} (h : Cov Y p) {c : ℂ} (hc : c ∉ Y) (hY : ∀ z, f c z ∈ Y → z ∈ Y)
    {x y : ℍ} (hxy : f c (p y) = p x) : ∃ I : ℍ → ℍ, Hol (up I) ∧ (∀ z, f c (p (I z)) = p z) ∧ I x = y := by
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := (isCoveringMapOn_f c).existsUnique_continuousMap_lifts
    (⟨p, h.hol.continuous⟩ : C(ℍ, ℂ)) (a₀ := x) (e₀ := p y) hxy
    fun z hz => hc (by have := h.maps z; rwa [show p z = c from hz] at this)
  have h3 : ∀ z, f c (F z) = p z := fun z => congrFun h2 z
  have h4 : Hol F := hol_of_lift' F.continuous (differentiable_f c) (fun z hz => by
    rw [(hasDerivAt_f c (F z)).deriv] at hz
    have hd0 : (D.val:ℂ)≠0 := Nat.cast_ne_zero.2 (by have := D.two_le;omega)
    have hn : D.val-1≠0 := by have := D.two_le;omega
    have h0 : F z = 0 := (pow_eq_zero_iff hn).1 ((mul_eq_zero.1 hz).resolve_left hd0)
    have := h3 z
    rw [h0] at this
    exact hc (by have h5 := h.maps z; rw [← this] at h5; simpa [f,criticalIter,zero_pow (show D.val≠0 by have := D.two_le;omega)] using h5)) h.hol h3
  obtain ⟨I, hI, hI1, hI2⟩ := h.lift h4 (fun z => hY _ (by rw [h3]; exact h.maps z)) (a := x) (b := y) h1.symm
  exact ⟨I, hI, fun z => by rw [hI1, h3], hI2⟩

/-- Inverse lifts of order `j` (paper, A.4). -/
lemma Cov.invLift {Y : Set ℂ} {p : ℍ → ℂ} (h : Cov Y p) {c : ℂ} (hc : c ∉ Y) (hY : ∀ z, f c z ∈ Y → z ∈ Y)
    (j : ℕ) {x y : ℍ} (hxy : (f c)^[j] (p y) = p x) :
    ∃ I : ℍ → ℍ, Hol (up I) ∧ (∀ z, (f c)^[j] (p (I z)) = p z) ∧ I x = y := by
  induction j generalizing y with
  | zero =>
    obtain ⟨g, -, hg, -, hg1, -, hg2, -⟩ := h.exists_iso h (a := x) (b := y) (by simpa using hxy)
    exact ⟨g, hg, fun z => by simpa using hg1 z, hg2⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply] at hxy
    have hmem : ∀ i w, (f c)^[i] w ∈ Y → w ∈ Y := by
      intro i; induction i with
      | zero => exact fun w hw => hw
      | succ i hi => exact fun w hw => hY _ (hi _ (by rwa [Function.iterate_succ_apply] at hw))
    obtain ⟨y', hy'⟩ := h.surj (f c (p y)) (hmem j _ (hxy ▸ h.maps x))
    obtain ⟨I, hI, hI1, hI2⟩ := ih (y := y') (by rw [hy', hxy])
    obtain ⟨J, hJ, hJ1, hJ2⟩ := h.invLift_one hc hY hy'.symm
    exact ⟨J ∘ I, hJ.up_comp hI, fun z => by
      rw [Function.iterate_succ_apply, Function.comp_apply, hJ1, hI1], by simp [hI2, hJ2]⟩

end

section

/-! ## Cusps, and inverse lifts that fix a cusp -/

/-- `e(z) = exp(2πiz)`. -/
noncomputable def ee (z : ℂ) : ℂ := exp (2 * π * I * z)

lemma ee_eq (z : ℂ) : Function.Periodic.qParam 1 z = ee z := by simp [Function.Periodic.qParam, ee]

lemma norm_ee (z : ℂ) : ‖ee z‖ = Real.exp (-(2 * π * z.im)) := by
  rw [← ee_eq, Function.Periodic.norm_qParam]; congr 1; ring

lemma ee_ne (z : ℂ) : ee z ≠ 0 := exp_ne_zero _

lemma ee_mem (z : ℍ) : ee z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_ee, Real.exp_lt_one_iff]
  have := z.im_pos
  simp only [UpperHalfPlane.coe_im]
  have := Real.pi_pos
  nlinarith [mul_pos this z.im_pos]

lemma exists_ee {t : ℂ} (h0 : t ≠ 0) (h1 : ‖t‖ < 1) : ∃ z : ℍ, ee z = t := by
  have h2 : 0 < (Function.Periodic.invQParam 1 t).im := by
    rw [Function.Periodic.im_invQParam]
    have := Real.log_neg (norm_pos_iff.2 h0) h1
    have := Real.pi_pos
    have : -1 / (2 * π) < 0 := by rw [neg_div]; simp; positivity
    nlinarith [mul_pos_of_neg_of_neg this ‹Real.log ‖t‖ < 0›]
  exact ⟨⟨_, h2⟩, by rw [← ee_eq]; exact Function.Periodic.qParam_right_inv one_ne_zero h0⟩

lemma differentiable_ee : Differentiable ℂ ee := by unfold ee; fun_prop

lemma ee_add_int (z : ℂ) (n : ℤ) : ee (z + n) = ee z := by
  rw [ee, ee, exp_eq_exp_iff_exists_int]; exact ⟨n, by ring⟩

lemma ee_eq_iff {z w : ℂ} : ee z = ee w ↔ ∃ n : ℤ, z = w + n := by
  rw [ee, ee, exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  have h : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [show 2 * π * I * w + n * (2 * π * I) = 2 * π * I * (w + n) by ring, mul_right_inj' h]

/-- Integer translations. -/
def tr (n : ℤ) (z : ℍ) : ℍ := (n : ℝ) +ᵥ z

@[simp] lemma coe_tr (n : ℤ) (z : ℍ) : (tr n z : ℂ) = z + n := by
  rw [tr, UpperHalfPlane.coe_vadd]; push_cast; ring

@[simp] lemma tr_im (n : ℤ) (z : ℍ) : (tr n z).im = z.im := UpperHalfPlane.vadd_im _ _

lemma hol_tr (n : ℤ) : Hol (up (tr n)) :=
  hol_of (g := fun z => z + n) (fun _ => by fun_prop) fun z => by simp

/-- `p` is a universal covering of `Y` normalized at the puncture `w`: it is `φ ∘ e` with the cusp chart `φ`
of `Y` at `w` (paper, Section 2.6 and Appendix A.1), extended by `φ(0) = w`. -/
structure Cusp (Y : Set ℂ) (w : ℂ) (p : ℍ → ℂ) : Prop extends Cov Y p where
  chart : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ φ 0 = w ∧ deriv φ 0 ≠ 0 ∧ ∀ z : ℍ, p z = φ (ee z)

lemma Cusp.tr_eq {Y : Set ℂ} {w : ℂ} {p : ℍ → ℂ} (h : Cusp Y w p) (n : ℤ) (z : ℍ) : p (tr n z) = p z := by
  obtain ⟨φ, -, -, -, h4⟩ := h.chart
  rw [h4, h4, coe_tr, ee_add_int]

/-- Points high in the cusp. -/
lemma small_ee {ρ : ℝ} (hρ : 0 < ρ) : ∃ H : ℝ, 0 < H ∧ ∀ z : ℂ, H < z.im → ‖ee z‖ < ρ := by
  refine ⟨max 1 (-Real.log ρ), by positivity, fun z hz => ?_⟩
  rw [norm_ee, ← Real.lt_log_iff_exp_lt hρ]
  have h1 := (le_max_left _ _).trans_lt hz
  have h2 := (le_max_right _ _).trans_lt hz
  nlinarith [Real.pi_gt_three]

/-- High in the cusp the covering is injective modulo translations. -/
lemma Cusp.high_inj {Y : Set ℂ} {w : ℂ} {p : ℍ → ℂ} (h : Cusp Y w p) :
    ∃ H : ℝ, 0 < H ∧ ∀ z z' : ℍ, H < z.im → H < z'.im → p z = p z' → ∃ n : ℤ, z' = tr n z := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h.chart
  have ha : AnalyticAt ℂ φ 0 := h1.analyticAt (ball_mem_nhds _ one_pos)
  obtain ⟨g, -, -, -, hg, -⟩ := exists_local_inverse ha rfl ha.differentiableAt.hasDerivAt h3
  obtain ⟨ρ, hρ, hg⟩ := Metric.eventually_nhds_iff.1 hg
  obtain ⟨H, hH, h5⟩ := small_ee hρ
  refine ⟨H, hH, fun z z' hz hz' hzz => ?_⟩
  have e1 := hg (y := ee z) (by simpa using h5 z hz)
  have e2 := hg (y := ee z') (by simpa using h5 z' hz')
  rw [← h4] at e1 e2
  rw [← hzz, e1] at e2
  obtain ⟨n, hn⟩ := ee_eq_iff.1 e2.symm
  exact ⟨n, UpperHalfPlane.ext (by simpa using hn)⟩

/-- Near the cusp `p` is close to `w`. -/
lemma Cusp.tendsto {Y : Set ℂ} {w : ℂ} {p : ℍ → ℂ} (h : Cusp Y w p) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ z : ℍ, H < z.im → ‖p z - w‖ < ε := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h.chart
  have ha : ContinuousAt φ 0 := (h1.analyticAt (ball_mem_nhds _ one_pos)).continuousAt
  obtain ⟨ρ, hρ, hg⟩ := Metric.continuousAt_iff.1 ha ε hε
  obtain ⟨H, hH, h5⟩ := small_ee hρ
  refine ⟨H, hH, fun z hz => ?_⟩
  have := hg (x := ee z) (by simpa using h5 z hz)
  rwa [h2, ← h4, dist_eq_norm] at this

/-- An inverse lift of `P` that fixes the cusp at `∞`: `I(z) = z + (i/2π) V(e(z))`, `Re V ≥ 0`. -/
structure InvL (P : ℂ → ℂ) (p : ℍ → ℂ) (J : ℍ → ℍ) (V : ℂ → ℂ) : Prop where
  hol : Hol (up J)
  lift : ∀ z, P (p (J z)) = p z
  diff : DifferentiableOn ℂ V (ball 0 1)
  form : ∀ z : ℍ, (J z : ℂ) = z + I / (2 * π) * V (ee z)
  re : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ (V t).re

/-- Construction of the inverse lift at a cusp (paper, proof of Lemma A.6(a), second case). -/
theorem Cusp.exists_invL {Y : Set ℂ} {w : ℂ} {p : ℍ → ℂ} (h : Cusp Y w p) {c : ℂ} (hc : c ∉ Y)
    (hY : ∀ z, f c z ∈ Y → z ∈ Y) {j : ℕ} (hw : (f c)^[j] w = w) {M : ℂ} (hM : HasDerivAt (f c)^[j] M w)
    (hM0 : M ≠ 0) : ∃ J V, InvL (f c)^[j] p J V ∧ V 0 = -log M⁻¹ := by
  set P := (f c)^[j] with hP
  have hPd : Differentiable ℂ P := (differentiable_f c).iterate j
  obtain ⟨φ, h1, h2, h3, h4⟩ := h.chart
  have ha : AnalyticAt ℂ φ 0 := h1.analyticAt (ball_mem_nhds _ one_pos)
  have hφ := ha.differentiableAt.hasDerivAt
  -- the local inverse branch in the cusp chart
  have hQ : AnalyticAt ℂ (P ∘ φ) 0 := (hPd.analyticAt _).comp ha
  have hQ' : HasDerivAt (P ∘ φ) (M * deriv φ 0) 0 := by
    have : HasDerivAt P M (φ 0) := by rw [h2]; exact hM
    exact this.comp 0 hφ
  obtain ⟨L, hL, hL0, hL', -, hL2⟩ := exists_local_inverse hQ (b := w) (by simp [h2, hw]) hQ'
    (mul_ne_zero hM0 h3)
  set B := L ∘ φ
  have hB : AnalyticAt ℂ B 0 := AnalyticAt.comp (by rw [h2]; exact hL) ha
  have hB0 : B 0 = 0 := by simp [B, h2, hL0]
  have hB' : HasDerivAt B M⁻¹ 0 := by
    have : HasDerivAt L (M * deriv φ 0)⁻¹ (φ 0) := by rw [h2]; exact hL'
    convert this.comp 0 hφ using 1
    field_simp
  have hB2 : ∀ᶠ t in 𝓝 0, P (φ (B t)) = φ t := by
    have : Tendsto φ (𝓝 0) (𝓝 w) := by have := hφ.continuousAt.tendsto; rwa [h2] at this
    exact this.eventually hL2
  -- its logarithm
  set q := dslope B 0
  have hq : AnalyticAt ℂ q 0 := by
    obtain ⟨s, hs, hsd⟩ := (hB.eventually_analyticAt.mono fun x hx => hx.differentiableAt).exists_mem
    refine DifferentiableOn.analyticAt (s := s) ((differentiableOn_dslope hs).2 fun x hx =>
      (hsd x hx).differentiableWithinAt) hs
  have hq0 : q 0 = M⁻¹ := by rw [show q 0 = deriv B 0 from dslope_same _ _, hB'.deriv]
  have hMi : M⁻¹ ≠ 0 := inv_ne_zero hM0
  set U : ℂ → ℂ := fun t => -log M⁻¹ - log (q t / M⁻¹)
  have hU0 : U 0 = -log M⁻¹ := by
    change -log M⁻¹ - log (q 0 / M⁻¹) = _
    rw [hq0, div_self hMi, log_one, sub_zero]
  have hU : AnalyticAt ℂ U 0 := by
    refine analyticAt_const.sub ((hq.div analyticAt_const hMi).clog ?_)
    simp [hq0, hMi]
  have hBU : ∀ᶠ t in 𝓝 0, B t = t * exp (-U t) := by
    have : ∀ᶠ t in 𝓝 0, q t ≠ 0 := hq.continuousAt.eventually_ne (by rw [hq0]; exact hMi)
    filter_upwards [this] with t ht
    have e1 : exp (-U t) = q t := by
      simp only [U]
      rw [neg_sub, sub_neg_eq_add, exp_add, exp_log (div_ne_zero ht hMi), exp_log hMi]
      field_simp
    have := sub_smul_dslope B 0 t
    rw [e1]
    simpa [hB0] using this.symm
  have hUK : ∀ᶠ t in 𝓝 0, ‖U t‖ < ‖U 0‖ + 1 := hU.continuousAt.norm.eventually_lt_const (by linarith)
  obtain ⟨ρ, hρ, hall⟩ := Metric.eventually_nhds_iff.1
    ((hU.eventually_analyticAt.and hUK).and (hB2.and hBU))
  obtain ⟨H₀, hH₀, hsm⟩ := small_ee hρ
  set H := max H₀ (‖U 0‖ + 1)
  have hall' : ∀ z : ℂ, H < z.im → AnalyticAt ℂ U (ee z) ∧ ‖U (ee z)‖ < ‖U 0‖ + 1 ∧
      P (φ (B (ee z))) = φ (ee z) ∧ B (ee z) = ee z * exp (-U (ee z)) := fun z hz => by
    obtain ⟨⟨a, b⟩, c, d⟩ := hall (y := ee z) (by simpa using hsm z ((le_max_left _ _).trans_lt hz))
    exact ⟨a, b, c, d⟩
  -- the local lift
  have hpi := Real.pi_gt_three
  have him : ∀ v : ℂ, (I / (2 * π) * v).im = v.re / (2 * π) := fun v => by
    rw [show I / (2 * π) * v = (I * v) / ((2 * π : ℝ) : ℂ) by push_cast; ring, div_ofReal_im]; simp
  set G : ℂ → ℂ := fun z => z + I / (2 * π) * U (ee z)
  have hGim : ∀ z : ℂ, H < z.im → 0 < (G z).im := fun z hz => by
    have e1 := (hall' z hz).2.1
    have e2 : -‖U (ee z)‖ ≤ (U (ee z)).re := (abs_le.1 (Complex.abs_re_le_norm _)).1
    have e3 := (le_max_right _ _).trans_lt hz
    have e4 : -‖U (ee z)‖ ≤ (U (ee z)).re / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [norm_nonneg (U (ee z))]
    simp only [G, add_im, him]
    linarith
  set J₀ : ℍ → ℍ := fun z => UpperHalfPlane.ofComplex (G z)
  have hJ₀ : ∀ z : ℍ, H < z.im → (J₀ z : ℂ) = G z := fun z hz => by
    simp only [J₀, UpperHalfPlane.ofComplex_apply_of_im_pos (hGim z hz)]
  have hee : ∀ z v : ℂ, ee (z + I / (2 * π) * v) = ee z * exp (-v) := fun z v => by
    rw [ee, ee, ← exp_add]; congr 1
    have : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp
    linear_combination v * I_sq
  have hJ₀2 : ∀ z : ℍ, H < z.im → P (p (J₀ z)) = p z := fun z hz => by
    obtain ⟨-, -, e1, e2⟩ := hall' z hz
    rw [h4, hJ₀ z hz, h4, ← e1, e2, ← hee]
  -- the global lift
  set z₀ : ℍ := ⟨⟨0, H + 1⟩, by simp only [H]; positivity⟩
  have hz₀ : H < z₀.im := by change H < H + 1; linarith
  obtain ⟨J, hJ, hJ1, hJ2⟩ := h.toCov.invLift hc hY j (x := z₀) (y := J₀ z₀) (hJ₀2 z₀ hz₀)
  have hPp : Hol (P ∘ p) := h.hol.post fun z => hPd _
  have hhigh : ∀ z : ℍ, H < z.im → ∀ᶠ z' : ℍ in 𝓝 z, H < z'.im := fun z hz =>
    UpperHalfPlane.continuous_im.continuousAt.eventually_const_lt hz
  have hGd : ∀ z : ℂ, H < z.im → DifferentiableAt ℂ G z := fun z hz => by
    have := (hall' z hz).1.differentiableAt
    have := this.comp z (differentiable_ee z)
    exact differentiableAt_id.add (this.const_mul _)
  have hJ₀c : ContinuousAt J₀ z₀ := by
    rw [UpperHalfPlane.isEmbedding_coe.continuousAt_iff]
    have e1 : ContinuousAt (fun z : ℍ => G z) z₀ :=
      ContinuousAt.comp (g := G) (hGd z₀ hz₀).continuousAt UpperHalfPlane.continuous_coe.continuousAt
    exact e1.congr ((hhigh z₀ hz₀).mono fun z hz => (hJ₀ z hz).symm)
  have hnear : ∀ᶠ z in 𝓝 z₀, J z = J₀ z := lift_unique_near hPp (h.dh_ne z₀) hJ hJ₀c hJ1
    ((hhigh z₀ hz₀).mono fun z hz => hJ₀2 z hz) hJ2
  -- `V`
  set v : ℍ → ℂ := fun z => -(2 * π * I) * ((J z : ℂ) - z)
  have hv : Hol v := fun z => ((hJ z).sub (hol_coe z)).const_mul _
  have hvU : ∀ z : ℍ, H < z.im → v z = U (ee z) := by
    have hO : IsOpen {z : ℂ | H < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hHp : ∀ z : ℂ, H < z.im → 0 < z.im := fun z hz => lt_trans (by positivity) hz
    have a1 : AnalyticOnNhd ℂ (v ∘ UpperHalfPlane.ofComplex) {z : ℂ | H < z.im} :=
      DifferentiableOn.analyticOnNhd (fun z hz => (hv ⟨z, hHp z hz⟩).differentiableWithinAt) hO
    have a2 : AnalyticOnNhd ℂ (U ∘ ee) {z : ℂ | H < z.im} :=
      DifferentiableOn.analyticOnNhd (fun z hz => ((hall' z hz).1.differentiableAt.comp z
        (differentiable_ee z)).differentiableWithinAt) hO
    have a3 := a1.eqOn_of_preconnected_of_eventuallyEq a2 (convex_halfSpace_im_gt H).isPreconnected
      (show (z₀ : ℂ) ∈ {z : ℂ | H < z.im} from hz₀) (eventually_coe (by
        filter_upwards [hnear, hhigh z₀ hz₀] with z e1 e2
        have hpc : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
        simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply, v, e1, hJ₀ z e2, G]
        field_simp
        linear_combination -(U (ee z)) * I_sq))
    intro z hz
    simpa using a3 hz
  have hvp : ∀ z : ℍ, v (((1 : ℝ)) +ᵥ z) = v z := by
    have hT := hol_tr 1
    have e0 : ∀ z : ℍ, tr 1 z = (1 : ℝ) +ᵥ z := fun z => by simp [tr]
    have := Hol.eq_of_eventuallyEq (hv.comp hT) hv (z₀ := z₀) ((hhigh z₀ hz₀).mono fun z hz => by
      rw [Function.comp_apply, hvU _ (by simpa using hz), hvU z hz, coe_tr, ee_add_int])
    intro z
    rw [← e0]; exact congrFun this z
  have hper := UpperHalfPlane.periodic_comp_ofComplex (h := 1) hvp
  set V := Function.Periodic.cuspFunction 1 (v ∘ UpperHalfPlane.ofComplex)
  have hVv : ∀ z : ℍ, V (ee z) = v z := fun z => by
    rw [← ee_eq]
    exact (Function.Periodic.eq_cuspFunction one_ne_zero hper z).trans (by simp)
  have hIinf : ∀ᶠ z in comap Complex.im atTop, H < z.im := tendsto_comap.eventually_gt_atTop H
  have hIv : ∀ᶠ z in comap Complex.im atTop, (v ∘ UpperHalfPlane.ofComplex) z = U (ee z) :=
    hIinf.mono fun z hz => by
      have hz0 : 0 < z.im := lt_trans (by positivity) hz
      rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz0]
      exact hvU ⟨z, hz0⟩ hz
  have hId : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ (v ∘ UpperHalfPlane.ofComplex) z :=
    hIinf.mono fun z hz => hv ⟨z, lt_trans (by positivity) hz⟩
  have hIU : Tendsto (v ∘ UpperHalfPlane.ofComplex) (comap Complex.im atTop) (𝓝 (U 0)) := by
    have e1 : Tendsto (fun z => U (Function.Periodic.qParam 1 z)) (comap Complex.im atTop) (𝓝 (U 0)) :=
      hU.continuousAt.tendsto.comp ((Function.Periodic.qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds)
    exact e1.congr' (hIv.mono fun z hz => by rw [hz, ee_eq])
  have hbd : BoundedAtFilter (comap Complex.im atTop) (v ∘ UpperHalfPlane.ofComplex) := hIU.isBigO_one ℝ
  have hV0 : DifferentiableAt ℂ V 0 :=
    Function.Periodic.differentiableAt_cuspFunction_zero one_pos hper hId hbd
  have hne : NeBot (comap Complex.im atTop) := by
    rw [comap_neBot_iff_frequently]
    exact Eventually.frequently (Eventually.of_forall fun y => ⟨⟨0, y⟩, rfl⟩)
  have hV0' : V 0 = U 0 := tendsto_nhds_unique
    (Function.Periodic.tendsto_at_I_inf one_pos hper hId hbd) hIU
  have hVd : DifferentiableOn ℂ V (ball 0 1) := fun t ht => by
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases eq_or_ne t 0 with rfl | h0
    · exact hV0
    · obtain ⟨z, rfl⟩ := exists_ee h0 (by simpa using ht)
      rw [← ee_eq]
      exact Function.Periodic.differentiableAt_cuspFunction one_ne_zero hper (hv z)
  have hform : ∀ z : ℍ, (J z : ℂ) = z + I / (2 * π) * V (ee z) := fun z => by
    have hpc : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [hVv]
    simp only [v]
    field_simp
    linear_combination ((J z : ℂ) - z) * I_sq
  have hre0 : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → 0 ≤ (V t).re := by
    set W : ℂ → ℂ := fun t => t * exp (-V t)
    have hWm : MapsTo W (ball 0 1) (closedBall 0 1) := fun t ht => by
      rcases eq_or_ne t 0 with rfl | h0
      · simp [W]
      · obtain ⟨z, rfl⟩ := exists_ee h0 (by simpa using ht)
        have : W (ee z) = ee (J z) := by rw [hform, hee]
        rw [this]; exact ball_subset_closedBall (ee_mem _)
    intro t ht h0
    have e1 := norm_le_norm_of_mapsTo_ball (f := W) (z := t)
      (differentiableOn_id.mul hVd.neg.cexp) hWm (by simp [W]) (by simpa using ht)
    rw [norm_mul, Complex.norm_exp] at e1
    have e2 : Real.exp (-V t).re ≤ 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith [norm_pos_iff.2 h0]
    rw [Real.exp_le_one_iff] at e2
    simpa using e2
  refine ⟨J, V, ⟨hJ, hJ1, hVd, hform, fun t ht => ?_⟩, hV0'.trans hU0⟩
  rcases eq_or_ne t 0 with rfl | h0
  · have e1 : Tendsto (fun t => (V t).re) (𝓝[≠] 0) (𝓝 (V 0).re) :=
      (Complex.continuous_re.continuousAt.comp hV0.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto e1 ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with t h1 h2
    exact hre0 t h2 h1
  · exact hre0 t ht h0

end

section

/-! ## Inverse lifts close to the identity (Lemma A.5 and the proof of Lemma A.6(a)) -/

section invl
variable {P : ℂ → ℂ} {p : ℍ → ℂ} {J : ℍ → ℍ} {V : ℂ → ℂ}

lemma InvL.hv (h : InvL P p J V) : Hol fun z : ℍ => V (ee z) := fun z => by
  have h1 : DifferentiableAt ℂ V (ee z) := h.diff.differentiableAt (isOpen_ball.mem_nhds (ee_mem z))
  exact hol_of (g := V ∘ ee) (fun z => (h.diff.differentiableAt (isOpen_ball.mem_nhds (ee_mem z))).comp _
    (differentiable_ee z)) (fun z => rfl) z

lemma InvL.growth (h : InvL P p J V) (z w : ℍ) : ‖V (ee z)‖ ≤ Real.exp (dist z w) * ‖V (ee w)‖ :=
  growth_re h.hv (fun z => h.re _ (ee_mem z)) z w

lemma im_aux (v : ℂ) : (I / (2 * π) * v).im = v.re / (2 * π) := by
  rw [show I / (2 * π) * v = (I * v) / ((2 * π : ℝ) : ℂ) by push_cast; ring, div_ofReal_im]; simp

lemma InvL.im_le (h : InvL P p J V) (z : ℍ) : z.im ≤ (J z).im := by
  have h1 := congrArg Complex.im (h.form z)
  rw [add_im, im_aux] at h1
  have h2 : 0 ≤ (V (ee z)).re / (2 * π) := div_nonneg (h.re _ (ee_mem z)) (by positivity)
  simp only [UpperHalfPlane.coe_im] at h1
  linarith

lemma InvL.dist_coe (h : InvL P p J V) (z : ℍ) : dist (z : ℂ) (J z) = ‖V (ee z)‖ / (2 * π) := by
  rw [h.form, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, norm_div, norm_I, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  simp
  ring

/-- Displacement of a point by a map that raises it by a bounded Euclidean amount. -/
lemma dist_le_of_im_le {z w : ℍ} (h : z.im ≤ w.im) : dist z w ≤ dist (z : ℂ) w / z.im := by
  refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt z w).trans ?_
  have h1 : z.im ≤ √(z.im * w.im) := Real.le_sqrt_of_sq_le (by nlinarith [z.im_pos])
  gcongr

lemma InvL.tr_comm (h : InvL P p J V) (n : ℤ) (z : ℍ) : J (tr n z) = tr n (J z) := by
  apply UpperHalfPlane.ext
  rw [h.form, coe_tr, coe_tr, h.form, ee_add_int]; ring

/-- In a horostrip a nontrivial inverse lift moves points by a definite amount. -/
lemma InvL.lower (h : InvL P p J V) (hne : ∃ z, J z ≠ z) (H : ℝ) (hH : 0 < H) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ y : ℍ, y.im ≤ H → κ ≤ dist y (J y) := by
  have h0 : ∀ z : ℍ, V (ee z) ≠ 0 := by
    intro z hz
    obtain ⟨w, hw⟩ := hne
    have := h.growth w z
    rw [hz, norm_zero, mul_zero] at this
    apply hw
    apply UpperHalfPlane.ext
    rw [h.form, norm_le_zero_iff.1 this]; ring
  let σ : ℝ → ℍ := fun x => ⟨⟨x, H⟩, hH⟩
  have hσ : Continuous σ := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    exact Complex.continuous_ofReal.comp continuous_id |>.add continuous_const |>.congr fun x => by
      show ((x : ℂ) + (H : ℂ) * I) = (⟨x, H⟩ : ℂ)
      apply Complex.ext <;> simp
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn ⟨0, by simp⟩
    ((h.hv.continuous.comp hσ).norm.continuousOn)
  set m := ‖V (ee (σ x₀))‖
  have hm : 0 < m := norm_pos_iff.2 (h0 _)
  have hπ := Real.pi_pos
  refine ⟨Real.log (1 + m / (2 * π * H)), Real.log_pos (by linarith [show 0 < m / (2 * π * H) by positivity]),
    fun y hy => ?_⟩
  -- compare with the point above `y` at height `H`
  have h1 : m ≤ ‖V (ee (σ y.re))‖ := by
    have e : ee (σ y.re) = ee (σ (Int.fract y.re)) := by
      rw [ee_eq_iff]
      exact ⟨⌊y.re⌋, by apply Complex.ext <;> simp [σ]⟩
    rw [e]
    exact hx₀ (mem_Icc.2 ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have h2 := h.growth (σ y.re) y
  have h3 : Real.exp (dist (σ y.re) y) = H / y.im := by
    rw [UpperHalfPlane.dist_of_re_eq (show (σ y.re).re = y.re from rfl), Real.dist_eq]
    have e : (σ y.re).im = H := rfl
    rw [e, ← Real.log_div hH.ne' y.im_pos.ne', abs_of_nonneg (Real.log_nonneg ((one_le_div y.im_pos).2 hy)),
      Real.exp_log (div_pos hH y.im_pos)]
  rw [h3] at h2
  have h4 := UpperHalfPlane.dist_coe_le (J y) y
  rw [dist_comm, h.dist_coe, dist_comm] at h4
  have h5 : m / (2 * π * H) ≤ Real.exp (dist y (J y)) - 1 := by
    have hy0 := y.im_pos
    have e1 : m * y.im ≤ H * ‖V (ee y)‖ := by
      have := h1.trans h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hy0] at this
      exact this
    rw [div_le_iff₀ (by positivity)] at h4 ⊢
    have : m * y.im ≤ ((Real.exp (dist y (J y)) - 1) * (2 * π * H)) * y.im := by nlinarith
    exact le_of_mul_le_mul_right this hy0
  rw [Real.log_le_iff_le_exp (by positivity)]
  linarith

/-- High in the cusp an inverse lift followed by a translation moves points little. -/
lemma InvL.high (h : InvL P p J V) (n : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ z : ℍ, H < z.im → dist z (tr n (J z)) ≤ ε := by
  have hc : ContinuousAt V 0 := (h.diff.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff.1 (hc.norm.eventually_lt_const (lt_add_one ‖V 0‖))
  obtain ⟨H, hH, h2⟩ := small_ee hρ
  set K := |(n : ℝ)| + (‖V 0‖ + 1)
  have hK : 0 < K := by positivity
  refine ⟨max H (K / ε), by positivity, fun z hz => ?_⟩
  have h3 := h1 (y := ee z) (by simpa using h2 z ((le_max_left _ _).trans_lt hz))
  have h4 := (le_max_right _ _).trans_lt hz
  refine (dist_le_of_im_le (by simpa using h.im_le z)).trans ?_
  rw [div_le_iff₀ z.im_pos]
  rw [div_lt_iff₀ hε] at h4
  have h5 : dist (z : ℂ) (tr n (J z)) ≤ K := by
    rw [coe_tr]
    calc dist (z : ℂ) ((J z : ℂ) + n) ≤ dist (z : ℂ) (J z) + dist (J z : ℂ) ((J z : ℂ) + n) := dist_triangle _ _ _
      _ = ‖V (ee z)‖ / (2 * π) + |(n : ℝ)| := by
        rw [h.dist_coe, dist_eq_norm (J z : ℂ), sub_add_cancel_left, norm_neg, Complex.norm_intCast]
      _ ≤ (‖V 0‖ + 1) + |(n : ℝ)| := by
        gcongr
        exact (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans h3.le
      _ = K := add_comm _ _
  linarith

/-- The set `S_w` of the paper, with `a = 2000` and `31` in place of `32`. -/
def Sset (V : ℂ → ℂ) (δ : ℝ) : Set ℍ := {z | 2000 * δ ≤ z.im ∧ z.im ≤ 4000 * δ ∧ ‖V (ee z)‖ ≤ 31 * δ}

/-- The point at Euclidean height `|s|` above `z`. -/
def vert (z : ℍ) (s : ℝ) : ℍ := ⟨⟨z.re, z.im + |s|⟩, add_pos_of_pos_of_nonneg z.im_pos (abs_nonneg s)⟩

@[simp] lemma vert_im (z : ℍ) (s : ℝ) : (vert z s).im = z.im + |s| := rfl
@[simp] lemma vert_re (z : ℍ) (s : ℝ) : (vert z s).re = z.re := rfl
lemma vert_zero (z : ℍ) : vert z 0 = z := UpperHalfPlane.ext (by apply Complex.ext <;> simp [vert])

lemma continuous_vert (z : ℍ) : Continuous (vert z) := by
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  have : Continuous fun s : ℝ => (z : ℂ) + (|s| : ℝ) * I := by fun_prop
  exact this.congr fun s => by apply Complex.ext <;> simp [vert]

/-- (A.29): `J` moves the points at distance at most `3/2` from the vertical line above a point of `S_w`
by at most `1/20`. -/
lemma InvL.move (h : InvL P p J V) {δ : ℝ} (hδ : 0 < δ) {z : ℍ} (hz : z ∈ Sset V δ) (s : ℝ) {z' : ℍ}
    (hz' : dist z' (vert z s) ≤ 3 / 2) : dist z' (J z') ≤ 1 / 20 := by
  refine (dist_le_of_im_le (h.im_le z')).trans ?_
  rw [h.dist_coe]
  obtain ⟨h1, -, h3⟩ := hz
  have hz0 := z.im_pos
  have h4 : Real.exp (dist (vert z s) z) = (z.im + |s|) / z.im := by
    rw [UpperHalfPlane.dist_of_re_eq (vert_re z s), Real.dist_eq, vert_im, ← Real.log_div (by positivity) hz0.ne',
      abs_of_nonneg (Real.log_nonneg ((one_le_div hz0).2 (by linarith [abs_nonneg s]))),
      Real.exp_log (by positivity)]
  have h5 := h.growth z' z
  have h6 : Real.exp (dist z' z) ≤ Real.exp (3 / 2) * ((z.im + |s|) / z.im) := by
    rw [← h4, ← Real.exp_add]
    exact Real.exp_le_exp.2 ((dist_triangle _ (vert z s) _).trans (by linarith))
  have h7 : z.im + |s| ≤ z'.im * Real.exp (3 / 2) := by
    have := UpperHalfPlane.im_le_im_mul_exp_dist (vert z s) z'
    rw [dist_comm] at this
    exact this.trans (by gcongr)
  have h8 : Real.exp (3 / 2) * Real.exp (3 / 2) ≤ 20.09 := by
    rw [← Real.exp_add, show (3 / 2 + 3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have := Real.exp_one_lt_d9
    calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by gcongr
      _ ≤ 20.09 := by norm_num
  have h9 : 31 * δ / z.im ≤ 31 / 2000 := by
    rw [div_le_div_iff₀ hz0 (by norm_num)]; linarith
  have h10 : ‖V (ee z')‖ ≤ 0.3114 * z'.im := by
    calc ‖V (ee z')‖ ≤ Real.exp (3 / 2) * ((z.im + |s|) / z.im) * (31 * δ) :=
          h5.trans (mul_le_mul h6 h3 (norm_nonneg _) (by positivity))
      _ = Real.exp (3 / 2) * (z.im + |s|) * (31 * δ / z.im) := by ring
      _ ≤ Real.exp (3 / 2) * (z'.im * Real.exp (3 / 2)) * (31 / 2000) := by gcongr
      _ = Real.exp (3 / 2) * Real.exp (3 / 2) * z'.im * (31 / 2000) := by ring
      _ ≤ 20.09 * z'.im * (31 / 2000) := by gcongr
      _ ≤ _ := by nlinarith [z'.im_pos]
  have hπ := Real.pi_gt_d2
  rw [div_div, div_le_iff₀ (by have := z'.im_pos; positivity)]
  nlinarith [z'.im_pos]

/-- A holomorphic self-map of `ℍ` that is close to the identity near `x` takes the value `x` near `x`. -/
lemma exists_preimage {F : ℍ → ℍ} (hF : Hol (up F)) {x : ℍ} (hm : ∀ z, dist z x ≤ 1 → dist z (F z) ≤ 1 / 20) :
    ∃ q, dist q x ≤ 1 / 20 ∧ F q = x := by
  have hx := x.im_pos
  have hexp : Real.exp (1 / 20) - 1 ≤ 0.0527 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 20) (by norm_num) (by norm_num)
    linarith [show (1 : ℝ) / (1 - 1 / 20) ≤ 1.0527 by norm_num]
  have hpos : ∀ z ∈ closedBall (x : ℂ) (x.im / 2), x.im / 2 ≤ z.im ∧ z.im ≤ 3 / 2 * x.im := fun z hz => by
    rw [mem_closedBall_iff_norm] at hz
    have := abs_le.1 ((Complex.abs_im_le_norm (z - x)).trans hz)
    simp only [sub_im, UpperHalfPlane.coe_im] at this
    constructor <;> linarith [this.1, this.2]
  have hnear : ∀ z : ℍ, (z : ℂ) ∈ closedBall (x : ℂ) (x.im / 2) → dist z x ≤ 1 := fun z hz => by
    refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt z x).trans ?_
    have h1 := (hpos _ hz).1
    rw [UpperHalfPlane.coe_im] at h1
    have h2 : x.im / 2 ≤ √(z.im * x.im) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [div_le_one (by positivity)]
    exact (mem_closedBall.1 hz).trans h2
  have hd : ∀ z : ℍ, (z : ℂ) ∈ closedBall (x : ℂ) (x.im / 2) → dist (F z : ℂ) z ≤ 0.08 * x.im := fun z hz => by
    have h1 := UpperHalfPlane.dist_coe_le (F z) z
    have h2 : Real.exp (dist (F z) z) - 1 ≤ 0.0527 := by
      rw [dist_comm]; linarith [Real.exp_le_exp.2 (hm z (hnear z hz))]
    have h3 := (hpos _ hz).2
    rw [UpperHalfPlane.coe_im] at h3
    calc dist (F z : ℂ) z ≤ z.im * 0.0527 := h1.trans (by gcongr)
      _ ≤ _ := by linarith
  set G := up F ∘ UpperHalfPlane.ofComplex
  have hG : ∀ z : ℍ, G z = F z := fun z => by simp [G]
  have hc : (x : ℂ) ∈ closedBall (x : ℂ) (x.im / 2) := mem_closedBall_self (by positivity)
  have hlow : ∀ z ∈ sphere (x : ℂ) (x.im / 2), 0.34 * x.im ≤ ‖G z - G x‖ := fun z hz => by
    have hz' := sphere_subset_closedBall hz
    obtain ⟨z, rfl⟩ : ∃ z' : ℍ, (z' : ℂ) = z := ⟨⟨z, by linarith [(hpos z hz').1]⟩, rfl⟩
    rw [hG, hG]
    have h1 := hd z hz'
    have h2 := hd x hc
    rw [mem_sphere_iff_norm] at hz
    rw [dist_eq_norm] at h1 h2
    have h3 : ‖(z : ℂ) - x‖ ≤ ‖(F z : ℂ) - F x‖ + ‖(F z : ℂ) - z‖ + ‖(F x : ℂ) - x‖ := by
      calc ‖(z : ℂ) - x‖ = ‖((F z : ℂ) - F x) - ((F z : ℂ) - z) + ((F x : ℂ) - x)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    linarith
  have hdiff : DiffContOnCl ℂ G (ball (x : ℂ) (x.im / 2)) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    have hz' := closure_ball_subset_closedBall hz
    exact (hF ⟨z, by linarith [(hpos z hz').1]⟩).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝 (x : ℂ), G z ≠ G x := by
    intro hcon
    have h1 : up F = fun _ => (F x : ℂ) := Hol.eq_of_eventuallyEq hF
      (hol_of (g := fun _ => (F x : ℂ)) (fun _ => by fun_prop) fun _ => rfl) (z₀ := x)
      ((UpperHalfPlane.continuous_coe.continuousAt.eventually hcon).mono fun z hz => by
        simpa [G] using hz)
    obtain ⟨z, hz⟩ : ∃ z, z ∈ sphere (x : ℂ) (x.im / 2) :=
      ⟨x + (x.im / 2 : ℝ), by rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]⟩
    have h2 := hlow z hz
    obtain ⟨z, rfl⟩ : ∃ z' : ℍ, (z' : ℂ) = z :=
      ⟨⟨z, by linarith [(hpos z (sphere_subset_closedBall hz)).1]⟩, rfl⟩
    have h3 := congrFun h1 z
    rw [hG, hG] at h2
    simp only [up_apply] at h3
    rw [h3, sub_self, norm_zero] at h2
    nlinarith
  have hsub := hdiff.ball_subset_image_closedBall (by positivity) hlow hfreq
  obtain ⟨q, hq, hqx⟩ := hsub (show (x : ℂ) ∈ ball (G x) (0.34 * x.im / 2) by
    rw [hG, mem_ball, dist_comm]; linarith [hd x hc])
  obtain ⟨q, rfl⟩ : ∃ z' : ℍ, (z' : ℂ) = q := ⟨⟨q, by linarith [(hpos q hq).1]⟩, rfl⟩
  rw [hG] at hqx
  have hqx' := UpperHalfPlane.ext hqx
  exact ⟨q, by simpa [hqx'] using hm q (hnear q hq), hqx'⟩

end invl

/-- The comparison (paper, Lemma A.5(a) and the end of the proof of Lemma A.6(a)): if two inverse lifts of the
same order, at cusps `(p, J)` and `(p', J')`, are both close to the identity near a common point, then the
identification `g` of the two coverings takes high points to high points. -/
theorem compare {Y : Set ℂ} {w : ℂ} {p p' : ℍ → ℂ} (h : Cusp Y w p) {P : ℂ → ℂ}
    (hP : Differentiable ℂ P) {J J' : ℍ → ℍ} {V V' : ℂ → ℂ} (hJ : InvL P p J V) (hJ' : InvL P p' J' V')
    (hne : ∃ z, J' z ≠ z) {g k : ℍ → ℍ} (hg : Hol (up g)) (hk : Hol (up k)) (hg1 : ∀ z, p' (g z) = p z)
    (hk1 : ∀ z, p (k z) = p' z) (hkg : ∀ z, k (g z) = z) (hkd : ∀ z w, dist (k z) (k w) = dist z w)
    (hgd : ∀ z w, dist (g z) (g w) = dist z w) {x : ℍ}
    (hm : ∀ z, dist z x ≤ 1 → dist z (J z) ≤ 1 / 20) (hm' : ∀ z, dist z (g x) ≤ 1 → dist z (J' z) ≤ 1 / 20)
    (hsep : ∀ y, p y = p x → (∀ n : ℤ, y ≠ tr n x) → 2 / 5 ≤ dist x y) (H : ℝ) :
    ∃ H', 0 < H' ∧ ∀ z : ℍ, H' < z.im → H < (g z).im := by
  have hQ : Hol (P ∘ p) := h.hol.post fun z => hP _
  set K : ℍ → ℍ := k ∘ J' ∘ g
  have hK : Hol (up K) := hk.up_comp (hJ'.hol.up_comp hg)
  have hKd : ∀ z, dist z (K z) = dist (g z) (J' (g z)) := fun z => by
    calc dist z (K z) = dist (k (g z)) (k (J' (g z))) := by rw [hkg]; rfl
      _ = _ := hkd _ _
  have hKl : ∀ z, P (p (K z)) = p z := fun z => by
    simp only [K, Function.comp_apply, hk1, hJ'.lift, hg1]
  obtain ⟨q, hq, hqx⟩ := exists_preimage hJ.hol hm
  obtain ⟨q', hq', hqx'⟩ := exists_preimage hK (x := x) fun z hz => by
    rw [hKd]; exact hm' _ (by rwa [hgd])
  have hpq : p q' = p q := by rw [← hKl q', hqx', ← hJ.lift q, hqx]
  obtain ⟨γ, -, hγ, -, hγ1, -, hγ2, -, -, hγd, -⟩ := h.toCov.exists_iso h.toCov hpq
  have hγx : dist x (γ x) ≤ 1 / 5 := by
    have e1 := dist_triangle4 x q q' (γ x)
    have e2 : dist q' (γ x) = dist q x := by rw [← hγ2, hγd]
    have e3 := dist_triangle_right q q' x
    rw [dist_comm x q] at e1
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℤ, γ x = tr n x := by
    by_contra hcon
    push Not at hcon
    linarith [hsep _ (hγ1 x) hcon]
  have hγt : γ = tr n := lift_unique h.hol (h.toCov.dh_ne x) hγ (hol_tr n) hγ1 (h.tr_eq n) hn
  have hq'n : q' = tr n q := by rw [← hγ2, hγt]
  have hJ3 : K = tr (-n) ∘ J := by
    refine lift_unique hQ (h.toCov.dh_ne (tr n q)) hK ((hol_tr _).up_comp hJ.hol) hKl (fun z => ?_) ?_
    · simp only [Function.comp_apply, h.tr_eq, hJ.lift]
    · rw [← hq'n, hqx', hq'n, Function.comp_apply, hJ.tr_comm, hqx]
      apply UpperHalfPlane.ext; simp
  obtain ⟨κ, hκ, h1⟩ := hJ'.lower hne (max H 1) (by positivity)
  obtain ⟨H', hH', h2⟩ := hJ.high (-n) (half_pos hκ)
  refine ⟨H', hH', fun z hz => ?_⟩
  by_contra hcon
  have h3 := h1 (g z) ((not_lt.1 hcon).trans (le_max_left _ _))
  have h4 := h2 z hz
  rw [← hKd, hJ3] at h3
  simp only [Function.comp_apply] at h3
  linarith

/-- Going down from the cusp (paper, proof of Lemma A.6(a)): above a point of `S_w` two points over the same
point of `Y` that do not differ by a translation have distance at least `1/2`. -/
theorem sep_vert {Y : Set ℂ} {w : ℂ} {p : ℍ → ℂ} (h : Cusp Y w p) {P : ℂ → ℂ}
    (hP : Differentiable ℂ P) {J : ℍ → ℍ} {V : ℂ → ℂ} (hJ : InvL P p J V) (hne : ∃ z, J z ≠ z) {δ : ℝ} (hδ : 0 < δ)
    {z : ℍ} (hz : z ∈ Sset V δ) {s : ℝ} (hs : 0 ≤ s) {y : ℍ} (hy : p y = p (vert z s))
    (hyn : ∀ n : ℤ, y ≠ tr n (vert z s)) : 1 / 2 ≤ dist (vert z s) y := by
  by_contra hcon
  push Not at hcon
  set Bad : Set ℝ := {s | 0 ≤ s ∧ ∃ y, p y = p (vert z s) ∧ (∀ n : ℤ, y ≠ tr n (vert z s)) ∧ dist (vert z s) y < 1 / 2}
  have hB : Bad.Nonempty := ⟨s, hs, y, hy, hyn, hcon⟩
  obtain ⟨H, hH, hinj⟩ := h.high_inj
  have hbdd : BddAbove Bad := by
    refine ⟨3 * H, fun s ⟨hs, y, hy, hyn, hd⟩ => ?_⟩
    by_contra hc
    push Not at hc
    have e1 : 3 * H < (vert z s).im := by rw [vert_im, abs_of_nonneg hs]; linarith [z.im_pos]
    have e2 := UpperHalfPlane.im_le_im_mul_exp_dist (vert z s) y
    have e3 : Real.exp (dist (vert z s) y) ≤ 3 := by
      calc _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have e4 : H < y.im := by nlinarith [y.im_pos]
    obtain ⟨n, hn⟩ := hinj (vert z s) y (by linarith) e4 hy.symm
    exact hyn n hn
  set t := sSup Bad
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.1 ((continuous_vert z).continuousAt (x := t))
    (1 / 100 : ℝ) (by norm_num)
  obtain ⟨s₁, hs₁, hlt⟩ := exists_lt_of_lt_csSup hB (show t - η < t by linarith)
  have hle : s₁ ≤ t := le_csSup hbdd hs₁
  obtain ⟨hs₁0, y₁, hy₁, hyn₁, hd₁⟩ := hs₁
  set s₂ := t + η / 2
  have hs₂ : s₂ ∉ Bad := fun hc => by have := le_csSup hbdd hc; simp only [s₂] at this; linarith
  have e1 := hcont (x := s₁) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have e2 := hcont (x := s₂) (by rw [Real.dist_eq, abs_lt]; constructor <;> simp only [s₂] <;> linarith)
  have e3 : dist (vert z s₁) (vert z s₂) ≤ 1 / 50 := by
    linarith [dist_triangle_right (vert z s₁) (vert z s₂) (vert z t)]
  set x := vert z s₁
  have hsep : ∀ y, p y = p x → (∀ n : ℤ, y ≠ tr n x) → 2 / 5 ≤ dist x y := by
    intro y hy hyn
    by_contra hc
    push Not at hc
    obtain ⟨γ, -, hγ, -, hγ1, -, hγ2, -, -, hγd, -⟩ := h.toCov.exists_iso h.toCov hy
    refine hs₂ ⟨by simp only [s₂]; linarith, γ (vert z s₂), hγ1 _, fun n hn => ?_, ?_⟩
    · have := lift_unique h.hol (h.toCov.dh_ne _) hγ (hol_tr n) hγ1 (h.tr_eq n) hn
      exact hyn n (by rw [← hγ2, this])
    · have e4 := dist_triangle4 (vert z s₂) x y (γ (vert z s₂))
      have e5 : dist y (γ (vert z s₂)) = dist x (vert z s₂) := by rw [← hγ2, hγd]
      rw [dist_comm (vert z s₂) x] at e4
      linarith
  obtain ⟨g, k, hg, hk, hg1, hk1, hg2, hkg, -, hgd, hkd⟩ := h.toCov.exists_iso h.toCov hy₁
  obtain ⟨H', hH', hup⟩ := compare h hP hJ hJ hne hg hk hg1 hk1 hkg hkd hgd (x := x)
    (fun z' hz' => hJ.move hδ hz s₁ (by linarith))
    (fun z' hz' => hJ.move hδ hz s₁ (by
      rw [hg2] at hz'
      have := dist_triangle z' y₁ x
      rw [dist_comm y₁ x] at this
      linarith)) hsep H
  -- a high point
  set z₁ := vert z (max H H')
  have hz₁ : max H H' < z₁.im := by
    rw [vert_im, abs_of_nonneg (by positivity)]; linarith [z.im_pos]
  obtain ⟨n, hn⟩ := hinj z₁ (g z₁) ((le_max_left _ _).trans_lt hz₁) (hup z₁ ((le_max_right _ _).trans_lt hz₁))
    (hg1 z₁).symm
  have := lift_unique h.hol (h.toCov.dh_ne _) hg (hol_tr n) hg1 (h.tr_eq n) hn
  exact hyn₁ n (by rw [← hg2, this])

/-- The sets `S_w` for the points of a cycle project injectively modulo translations and to disjoint sets. -/
theorem same_end {Y : Set ℂ} {w w' : ℂ} {p p' : ℍ → ℂ} (h : Cusp Y w p) (h' : Cusp Y w' p') {P : ℂ → ℂ}
    (hP : Differentiable ℂ P) {J J' : ℍ → ℍ} {V V' : ℂ → ℂ} (hJ : InvL P p J V) (hJ' : InvL P p' J' V')
    (hne : ∃ z, J z ≠ z) (hne' : ∃ z, J' z ≠ z) {δ : ℝ} (hδ : 0 < δ) {z z' : ℍ} (hz : z ∈ Sset V δ)
    (hz' : z' ∈ Sset V' δ) (hzz : p' z' = p z) : w = w' ∧ (p = p' → ∃ n : ℤ, z' = tr n z) := by
  obtain ⟨g, k, hg, hk, hg1, hk1, hg2, hkg, -, hgd, hkd⟩ := h.toCov.exists_iso h'.toCov hzz
  have hup := compare h hP hJ hJ' hne' hg hk hg1 hk1 hkg hkd hgd (x := z)
    (fun x hx => hJ.move hδ hz 0 (by rw [vert_zero]; linarith))
    (fun x hx => hJ'.move hδ hz' 0 (by rw [vert_zero, ← hg2]; linarith))
    (fun y hy hyn => by
      have := sep_vert h hP hJ hne hδ hz le_rfl (y := y) (by rwa [vert_zero]) (by rwa [vert_zero])
      rw [vert_zero] at this; linarith)
  constructor
  · by_contra hcon
    have hε : 0 < ‖w - w'‖ / 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hcon); positivity
    obtain ⟨H₁, hH₁, h1⟩ := h.tendsto hε
    obtain ⟨H₂, hH₂, h2⟩ := h'.tendsto hε
    obtain ⟨H', hH', h3⟩ := hup H₂
    set z₁ := vert z (max H₁ H')
    have hz₁ : max H₁ H' < z₁.im := by
      rw [vert_im, abs_of_nonneg (by positivity)]; linarith [z.im_pos]
    have e1 := h1 z₁ ((le_max_left _ _).trans_lt hz₁)
    have e2 := h2 (g z₁) (h3 z₁ ((le_max_right _ _).trans_lt hz₁))
    rw [hg1] at e2
    have := norm_sub_le (p z₁ - w') (p z₁ - w)
    rw [show p z₁ - w' - (p z₁ - w) = w - w' by ring] at this
    linarith
  · rintro rfl
    obtain ⟨H, hH, hinj⟩ := h.high_inj
    obtain ⟨H', hH', h3⟩ := hup H
    set z₁ := vert z (max H H')
    have hz₁ : max H H' < z₁.im := by
      rw [vert_im, abs_of_nonneg (by positivity)]; linarith [z.im_pos]
    obtain ⟨n, hn⟩ := hinj z₁ (g z₁) ((le_max_left _ _).trans_lt hz₁) (h3 z₁ ((le_max_right _ _).trans_lt hz₁))
      (hg1 z₁).symm
    exact ⟨n, by rw [← hg2, lift_unique h.hol (h.toCov.dh_ne _) hg (hol_tr n) hg1 (h.tr_eq n) hn]⟩

end

section

/-! ## Areas -/

lemma ee_circle (x y : ℝ) : ee (x + y * I) = circleMap 0 (Real.exp (-(2 * π * y))) (2 * π * x) := by
  rw [circleMap_zero, Complex.ofReal_exp, ee, ← exp_add]
  congr 1; push_cast; linear_combination 2 * π * y * I_sq

/-- `S_w` contains a definite proportion of every horizontal segment of length `1` in its strip. -/
lemma slice {V : ℂ → ℂ} (hV : DifferentiableOn ℂ V (ball 0 1)) (hre : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ (V t).re)
    {δ : ℝ} (hδ : 0 < δ) (h0 : ‖V 0‖ ≤ 2 * δ) {y : ℝ} (hy : 0 < y) :
    ENNReal.ofReal (7 / 90) ≤ volume {x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ ‖V (ee (x + y * I))‖ ≤ 31 * δ} := by
  set r := Real.exp (-(2 * π * y))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos Real.pi_pos hy; linarith)
  have hmem : ∀ x : ℝ, ee (x + y * I) ∈ ball (0 : ℂ) 1 := fun x =>
    ee_mem ⟨x + y * I, by simpa using hy⟩
  set G : ℂ → ℂ := fun t => (V t + δ)⁻¹
  have hge : ∀ t ∈ ball (0 : ℂ) 1, δ ≤ (V t + δ).re := fun t ht => by simpa using hre t ht
  have hne : ∀ t ∈ ball (0 : ℂ) 1, V t + δ ≠ 0 := fun t ht h => by
    have := hge t ht; rw [h, zero_re] at this; linarith
  have hG : DifferentiableOn ℂ G (ball 0 1) := (hV.add_const _).inv hne
  have hGc : ContinuousOn G (ball 0 1) := hG.continuousOn
  have hline : Continuous fun x : ℝ => ee (x + y * I) := differentiable_ee.continuous.comp (by fun_prop)
  have hcont : Continuous fun x : ℝ => G (ee (x + y * I)) :=
    hGc.comp_continuous hline hmem
  have hVcont : Continuous fun x : ℝ => ‖V (ee (x + y * I))‖ :=
    (hV.continuousOn.comp_continuous hline hmem).norm
  have hmean : ∫ x in (0 : ℝ)..1, G (ee (x + y * I)) = G 0 := by
    have h1 : DiffContOnCl ℂ G (ball 0 |r|) := by
      refine DifferentiableOn.diffContOnCl (hG.mono ?_)
      rw [abs_of_pos hr0]
      exact closure_ball_subset_closedBall.trans (closedBall_subset_ball hr1)
    have h2 := h1.circleAverage
    rw [Real.circleAverage_def] at h2
    have h3 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun θ => G (circleMap 0 r θ)) (c := 2 * π) (by positivity)
    simp only [mul_zero, mul_one] at h3
    rw [← h2, ← h3]
    exact intervalIntegral.integral_congr fun x _ => by simp only [ee_circle]; rfl
  set A := {x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧ ‖V (ee (x + y * I))‖ ≤ 31 * δ}
  have hA : MeasurableSet A := measurableSet_Ioc.inter (isClosed_le hVcont continuous_const).measurableSet
  have hAf : volume A ≠ ⊤ := ((measure_mono (show A ⊆ Ioc (0 : ℝ) 1 from fun x hx => hx.1)).trans_lt
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne
  have hG0 : 1 / (9 * δ) ≤ (G 0).re := by
    have e1 := hge 0 (mem_ball_self one_pos)
    have e2 : ‖V 0 + δ‖ ≤ 3 * δ := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hδ.le]; linarith
    have e3 : 0 < ‖V 0 + δ‖ := norm_pos_iff.2 (hne 0 (mem_ball_self one_pos))
    simp only [G, inv_re, normSq_eq_norm_sq]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul e2 e2 e3.le (by positivity : 0 ≤ 3 * δ)]
  have hpt : ∀ x ∈ Ioc (0 : ℝ) 1, (G (ee (x + y * I))).re ≤ 1 / (30 * δ) + A.indicator (fun _ => 1 / δ) x := by
    intro x hx
    have e1 := hge _ (hmem x)
    have e2 : (G (ee (x + y * I))).re ≤ ‖V (ee (x + y * I)) + δ‖⁻¹ := by
      rw [← norm_inv]; exact Complex.re_le_norm _
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
      have : ‖V (ee (x + y * I)) + δ‖⁻¹ ≤ 1 / δ := by
        rw [one_div]; exact inv_anti₀ hδ (e1.trans (Complex.re_le_norm _))
      have : 0 ≤ 1 / (30 * δ) := by positivity
      linarith
    · rw [indicator_of_notMem hxA]
      have e3 : 31 * δ < ‖V (ee (x + y * I))‖ := by
        by_contra hc; exact hxA ⟨hx, not_lt.1 hc⟩
      have e4 : 30 * δ ≤ ‖V (ee (x + y * I)) + δ‖ := by
        have := norm_sub_norm_le (V (ee (x + y * I))) (-(δ : ℂ))
        rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ.le] at this
        linarith
      have : ‖V (ee (x + y * I)) + δ‖⁻¹ ≤ 1 / (30 * δ) := by
        rw [one_div]; exact inv_anti₀ (by positivity) e4
      linarith
  have hint : (G 0).re ≤ 1 / (30 * δ) + (volume A).toReal * (1 / δ) := by
    have h1 : (G 0).re = ∫ x in Ioc (0 : ℝ) 1, (G (ee (x + y * I))).re := by
      rw [← hmean, intervalIntegral.integral_of_le zero_le_one]
      exact (integral_re (𝕜 := ℂ) ((hcont.continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self)).symm
    have hi : IntegrableOn (A.indicator fun _ => 1 / δ) (Ioc (0 : ℝ) 1) :=
      (integrableOn_const (by simp)).indicator hA
    have h2 : ∫ x in Ioc (0 : ℝ) 1, (1 / (30 * δ) + A.indicator (fun _ => 1 / δ) x)
        = 1 / (30 * δ) + (volume A).toReal * (1 / δ) := by
      rw [integral_add (integrableOn_const (by simp)) hi, setIntegral_indicator hA,
        inter_eq_self_of_subset_right (show A ⊆ Ioc (0 : ℝ) 1 from fun x hx => hx.1)]
      simp [Measure.real]
    rw [h1, ← h2]
    exact setIntegral_mono_on
      (((Complex.continuous_re.comp hcont).continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self)
      ((integrableOn_const (by simp)).add hi) measurableSet_Ioc hpt
  rw [← ENNReal.ofReal_toReal hAf]
  apply ENNReal.ofReal_le_ofReal
  have e := hG0.trans hint
  have e1 : 1 / (9 * δ) = 1 / 9 * (1 / δ) := by field_simp
  have e2 : 1 / (30 * δ) = 1 / 30 * (1 / δ) := by field_simp
  rw [e1, e2, ← add_mul] at e
  have := le_of_mul_le_mul_right e (by positivity)
  linarith

/-- A fundamental part of `S_w` for the translations. -/
def Efun (V : ℂ → ℂ) (δ : ℝ) : Set ℍ := {z | z ∈ Sset V δ ∧ z.re ∈ Ioc (0 : ℝ) 1}

lemma InvL.measurable_E {P : ℂ → ℂ} {p : ℍ → ℂ} {J : ℍ → ℍ} {V : ℂ → ℂ} (h : InvL P p J V) (δ : ℝ) :
    MeasurableSet (Efun V δ) := by
  have h1 : Continuous fun z : ℍ => ‖V (ee z)‖ := h.hv.continuous.norm
  exact ((isClosed_le continuous_const UpperHalfPlane.continuous_im).inter
    ((isClosed_le UpperHalfPlane.continuous_im continuous_const).inter
    (isClosed_le h1 continuous_const))).measurableSet.inter
    (UpperHalfPlane.continuous_re.measurable measurableSet_Ioc)

/-- Area of `S_w` modulo translations. -/
lemma InvL.area {P : ℂ → ℂ} {p : ℍ → ℂ} {J : ℍ → ℍ} {V : ℂ → ℂ} (h : InvL P p J V) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ‖V 0‖ ≤ 2 * δ) : ENNReal.ofReal (1 / (104000 * δ)) ≤ volume (Efun V δ) := by
  set M : Set ℂ := (↑) '' Efun V δ
  have hM : MeasurableSet M := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.2 (h.measurable_E δ)
  have hMi : ∀ z ∈ M, 0 < z.im ∧ z.im ≤ 4000 * δ := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨z.im_pos, hz.1.2.1⟩
  -- Lebesgue area
  have hleb : ENNReal.ofReal (7 / 90) * ENNReal.ofReal (2000 * δ) ≤ volume M := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    rw [← hmp.measure_preimage hM.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply_symm (hmp.measurable hM)]
    calc ENNReal.ofReal (7 / 90) * ENNReal.ofReal (2000 * δ)
        = ∫⁻ _ in Icc (2000 * δ) (4000 * δ), ENNReal.ofReal (7 / 90) := by
          rw [setLIntegral_const, Real.volume_Icc]; congr 2; ring
      _ ≤ ∫⁻ y in Icc (2000 * δ) (4000 * δ),
          volume ((fun x : ℝ => (x, y)) ⁻¹' (Complex.measurableEquivRealProd.symm ⁻¹' M)) := by
          refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
          have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy.1
          refine (slice h.diff h.re hδ h0 hy0).trans (measure_mono fun x hx => ?_)
          have e : Complex.measurableEquivRealProd.symm (x, y) = x + y * I := by
            apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
          rw [mem_preimage, mem_preimage, e]
          exact ⟨⟨x + y * I, by simpa using hy0⟩, ⟨⟨by change _ ≤ (x + y * I : ℂ).im; simpa using hy.1,
            by change (x + y * I : ℂ).im ≤ _; simpa using hy.2, hx.2⟩, by
            change (x + y * I : ℂ).re ∈ _; simpa using hx.1⟩, rfl⟩
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [UpperHalfPlane.volume_eq_lintegral]
  calc ENNReal.ofReal (1 / (104000 * δ))
      ≤ ENNReal.ofReal ((1 / (4000 * δ)) ^ 2) * (ENNReal.ofReal (7 / 90) * ENNReal.ofReal (2000 * δ)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have : (1 / (4000 * δ)) ^ 2 * (7 / 90 * (2000 * δ)) = 7 / 720000 * (1 / δ) := by field_simp; norm_num
        rw [this, show 1 / (104000 * δ) = 1 / 104000 * (1 / δ) by field_simp]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ ENNReal.ofReal ((1 / (4000 * δ)) ^ 2) * volume M := by gcongr
    _ = ∫⁻ _ in M, ENNReal.ofReal ((1 / (4000 * δ)) ^ 2) := by rw [setLIntegral_const]
    _ ≤ _ := by
        refine setLIntegral_mono' hM fun z hz => ?_
        obtain ⟨h1, h2⟩ := hMi z hz
        rw [ENNReal.ofReal, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
        push_cast
        rw [Real.norm_of_nonneg h1.le]
        gcongr

/-- Change of variables for holomorphic maps of `ℍ` whose hyperbolic derivative is at least `κ`. -/
lemma volume_image_ge {F : ℍ → ℍ} (hF : Hol (up F)) {E : Set ℍ} (hE : MeasurableSet E) (hi : InjOn F E)
    {κ : ℝ} (hκ : 0 ≤ κ) (hd : ∀ z ∈ E, κ * (F z).im ≤ ‖dh (up F) z‖ * z.im) :
    ENNReal.ofReal (κ ^ 2) * volume E ≤ volume (F '' E) := by
  set G := up F ∘ UpperHalfPlane.ofComplex
  have hG : ∀ z : ℍ, G z = F z := fun z => by simp [G]
  set M : Set ℂ := (↑) '' E
  have hM : MeasurableSet M := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.2 hE
  have hGM : ((↑) '' (F '' E) : Set ℂ) = G '' M := by
    rw [image_image, image_image]; exact image_congr fun z _ => (hG z).symm
  have hinj : InjOn G M := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hG, hG] at h
    rw [hi hz hw (UpperHalfPlane.ext h)]
  rw [UpperHalfPlane.volume_eq_lintegral, UpperHalfPlane.volume_eq_lintegral, hGM,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hM
      (f' := fun s => (ContinuousLinearMap.toSpanSingleton ℂ (deriv G s)).restrictScalars ℝ) ?_ hinj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine setLIntegral_mono' hM ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [KoebeQuarter.abs_det_smulRight, hG]
    have h1 := hd z hz
    change κ * (F z).im ≤ ‖deriv G z‖ * z.im at h1
    have h2 := (F z).im_pos
    have h3 := z.im_pos
    rw [ENNReal.ofReal, ENNReal.ofReal, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), UpperHalfPlane.coe_im,
      UpperHalfPlane.coe_im, Real.norm_of_nonneg h2.le, Real.norm_of_nonneg h3.le, ← mul_pow, ← mul_pow]
    have : κ * (1 / z.im) ≤ ‖deriv G z‖ * (1 / (F z).im) := by
      rw [mul_one_div, mul_one_div, div_le_div_iff₀ h3 h2]; exact h1
    gcongr
  · rintro _ ⟨z, hz, rfl⟩
    exact ((hF.hd z).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

/-- **The embedded area.** `Z` is a finite set of punctures of `Y`; at each of them there is an inverse lift
of the same map `P` with `|V(0)| ≤ 2δ`. Then `ℍ` contains a set on which the covering is injective, whose area
is at least `|Z| / (104000 δ)`, and which lies over the sets `S_w`. -/
theorem embedded_area {Y : Set ℂ} {p₀ : ℍ → ℂ} (h₀ : Cov Y p₀) {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    {Z : Finset ℂ} {p : ℂ → ℍ → ℂ} {J : ℂ → ℍ → ℍ} {V : ℂ → ℂ → ℂ} (hp : ∀ w ∈ Z, Cusp Y w (p w))
    (hJ : ∀ w ∈ Z, InvL P (p w) (J w) (V w)) (hne : ∀ w ∈ Z, ∃ z, J w z ≠ z) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ w ∈ Z, ‖V w 0‖ ≤ 2 * δ) :
    ∃ E : Set ℍ, MeasurableSet E ∧ InjOn p₀ E ∧ ENNReal.ofReal (Z.card / (104000 * δ)) ≤ volume E ∧
      ∀ z ∈ E, ∃ w ∈ Z, ∃ z' ∈ Sset (V w) δ, p₀ z = p w z' := by
  have key : ∀ w ∈ Z, ∃ g k : ℍ → ℍ, Hol (up g) ∧ Hol (up k) ∧ (∀ z, p₀ (g z) = p w z) ∧
      (∀ z, k (g z) = z) ∧ (∀ z, g (k z) = z) := fun w hw => by
    obtain ⟨b, hb⟩ := h₀.surj _ ((hp w hw).maps UpperHalfPlane.I)
    obtain ⟨g, k, h1, h2, h3, -, -, h4, h5, -⟩ := (hp w hw).toCov.exists_iso h₀ hb
    exact ⟨g, k, h1, h2, h3, h4, h5⟩
  choose! g k hg hk hg1 hkg hgk using key
  have hinj : ∀ w ∈ Z, ∀ w' ∈ Z, ∀ z ∈ Efun (V w) δ, ∀ z' ∈ Efun (V w') δ,
      p w' z' = p w z → w = w' ∧ z = z' := by
    intro w hw w' hw' z hz z' hz' hzz
    obtain ⟨h1, h2⟩ := same_end (hp w hw) (hp w' hw') hP (hJ w hw) (hJ w' hw') (hne w hw) (hne w' hw') hδ
      hz.1 hz'.1 hzz
    subst h1
    refine ⟨rfl, ?_⟩
    obtain ⟨n, hn⟩ := h2 rfl
    have e1 := hz.2; have e2 := hz'.2
    have e3 : z'.re = n + z.re := by rw [hn]; exact UpperHalfPlane.vadd_re _ _
    rw [e3] at e2
    have e4 : (n : ℝ) < 1 := by linarith [e1.1, e2.2]
    have e5 : (-1 : ℝ) < n := by linarith [e1.2, e2.1]
    have e6 : n < 1 := by exact_mod_cast e4
    have e7 : -1 < n := by exact_mod_cast e5
    have e8 : n = 0 := by lia
    rw [hn, e8]; exact UpperHalfPlane.ext (by simp)
  have himg : ∀ w ∈ Z, g w '' Efun (V w) δ = k w ⁻¹' Efun (V w) δ := fun w hw => by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; rwa [mem_preimage, hkg w hw]
    · intro hz; exact ⟨k w z, hz, hgk w hw z⟩
  have hmeas : ∀ w ∈ Z, MeasurableSet (g w '' Efun (V w) δ) := fun w hw => by
    rw [himg w hw]; exact (hk w hw).upc.measurable ((hJ w hw).measurable_E δ)
  refine ⟨⋃ w ∈ Z, g w '' Efun (V w) δ, Finset.measurableSet_biUnion _ hmeas, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [mem_iUnion] at ha hb
    obtain ⟨w, hw, z, hz, rfl⟩ := ha
    obtain ⟨w', hw', z', hz', rfl⟩ := hb
    rw [hg1 w hw, hg1 w' hw'] at hab
    obtain ⟨rfl, rfl⟩ := hinj w hw w' hw' z hz z' hz' hab.symm
    rfl
  · rw [measure_biUnion_finset _ hmeas]
    · have h1 : ∀ w ∈ Z, ENNReal.ofReal (1 / (104000 * δ)) ≤ volume (g w '' Efun (V w) δ) := fun w hw => by
        refine ((hJ w hw).area hδ (h0 w hw)).trans ?_
        have hd : ∀ z ∈ Efun (V w) δ, 1 * (g w z).im ≤ ‖dh (up (g w)) z‖ * z.im := fun z _ => by
          have e1 := sp_deriv (hk w hw) (g w z)
          have e2 := dh_comp (f := up (k w)) (hk w hw) (hg w hw) z
          have e3 : up (k w) ∘ g w = up id := by funext z; simp [hkg w hw]
          rw [e3, dh_id] at e2
          have e4 : 1 = ‖dh (up (k w)) (g w z)‖ * ‖dh (up (g w)) z‖ := by rw [← norm_mul, ← e2, norm_one]
          rw [hkg w hw] at e1
          calc 1 * (g w z).im = ‖dh (up (g w)) z‖ * (‖dh (up (k w)) (g w z)‖ * (g w z).im) := by
                rw [← mul_assoc, mul_comm ‖dh (up (g w)) z‖, ← e4]
            _ ≤ _ := by gcongr
        simpa using volume_image_ge (hg w hw) ((hJ w hw).measurable_E δ)
          (fun a _ b _ hab => by rw [← hkg w hw a, hab, hkg w hw]) zero_le_one hd
      calc ENNReal.ofReal (Z.card / (104000 * δ)) = ∑ _ ∈ Z, ENNReal.ofReal (1 / (104000 * δ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        _ ≤ _ := Finset.sum_le_sum h1
    · intro w hw w' hw' hww
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
      refine hww (hinj w hw w' hw' z hz z' hz' ?_).1
      rw [← hg1 w hw, ← hg1 w' hw', he]
  · intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨w, hw, z', hz', rfl⟩ := hz
    exact ⟨w, hw, z', hz'.1, hg1 w hw z'⟩

end

section

/-! ## The two textbook inputs -/

/-- PROVED (`PlaneRest.cuspUniformization`; uniformization theorem, with the cusp chart at an isolated puncture). A plane domain `Y` that omits
two points has a holomorphic universal covering by `ℍ`, which at an isolated point `w` of the complement can be
normalized as `φ ∘ e`, with `φ` holomorphic on the disk, `φ(0) = w`, `φ'(0) ≠ 0`. -/
def CuspUniformization : Prop := ∀ (Y : Set ℂ) (w : ℂ), IsOpen Y → IsConnected Y → w ∉ Y →
  (∀ᶠ z in 𝓝[≠] w, z ∈ Y) → (∃ b, b ≠ w ∧ b ∉ Y) → ∃ p, Cusp Y w p

/-- PROVED (`Gauss.gaussBonnet`; Gauss-Bonnet). The plane with `N ≥ 2` punctures has hyperbolic area `2π(N-1)`; so a measurable set
on which the universal covering is injective has at most this area. -/
def GaussBonnet : Prop := ∀ S : Finset ℂ, 2 ≤ S.card → ∀ p, Cov ((S : Set ℂ)ᶜ) p → ∀ E : Set ℍ,
  MeasurableSet E → InjOn p E → volume E ≤ ENNReal.ofReal (2 * π * (S.card - 1))

/-! ## Cycles of `f_c` -/

/-- `z` lies on a cycle of `f_c` of exact period `l` with multiplier `m`. -/
structure IsCycle (c : ℂ) (l : ℕ) (z m : ℂ) : Prop where
  pos : 0 < l
  per : Function.minimalPeriod (f c) z = l
  mult : deriv (f c)^[l] z = m

variable {c z m : ℂ} {l : ℕ}

/-- The points of the cycle. -/
noncomputable def cyc (c : ℂ) (l : ℕ) (z : ℂ) : Finset ℂ := (Finset.range l).image fun i => (f c)^[i] z

lemma IsCycle.fix (h : IsCycle c l z m) : (f c)^[l] z = z := by
  have := Function.iterate_minimalPeriod (f := f c) (x := z)
  rwa [h.per] at this

lemma IsCycle.card (h : IsCycle c l z m) : (cyc c l z).card = l := by
  rw [cyc, Finset.card_image_of_injOn, Finset.card_range]
  have := Function.iterate_injOn_Iio_minimalPeriod (f := f c) (x := z)
  rw [h.per] at this
  exact this.mono fun i hi => by simpa using hi

lemma IsCycle.mem (h : IsCycle c l z m) (i : ℕ) : (f c)^[i] z ∈ cyc c l z := by
  refine Finset.mem_image.2 ⟨i % l, Finset.mem_range.2 (Nat.mod_lt _ h.pos), ?_⟩
  have := Function.iterate_mod_minimalPeriod_eq (f := f c) (x := z) (n := i)
  rwa [h.per] at this

lemma IsCycle.exists_of_mem {w : ℂ} (h : w ∈ cyc c l z) : ∃ i, (f c)^[i] z = w := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h; exact ⟨i, hi⟩

lemma IsCycle.maps (h : IsCycle c l z m) {w : ℂ} (hw : w ∈ cyc c l z) : f c w ∈ cyc c l z := by
  obtain ⟨i, rfl⟩ := IsCycle.exists_of_mem hw
  rw [← Function.iterate_succ_apply' (f c)]; exact h.mem _

lemma IsCycle.fix_of_mem (h : IsCycle c l z m) {w : ℂ} (hw : w ∈ cyc c l z) : (f c)^[l] w = w := by
  obtain ⟨i, rfl⟩ := IsCycle.exists_of_mem hw
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h.fix]

/-- The multiplier is the same at all points of the cycle. -/
lemma IsCycle.hasDerivAt (h : IsCycle c l z m) (_hm : m ≠ 0) {w : ℂ} (hw : w ∈ cyc c l z) :
    HasDerivAt (f c)^[l] m w := by
  obtain ⟨i,rfl⟩ := IsCycle.exists_of_mem hw
  have hz : PeriodicPointOfPeriod D.val c z l := ⟨h.pos,h.fix⟩
  have hm : cycleMultiplier D.val c z l=m := by rw [← deriv_iterate_eq_cycleMultiplier];exact h.mult
  have hh := hasDerivAt_orbitPoint D.val c (orbitPoint D.val c z i) l
  rw [cycleMultiplier_periodic_shift hz,hm] at hh
  exact hh

lemma IsCycle.hasDerivAt_mul (h : IsCycle c l z m) (hm : m ≠ 0) {w : ℂ} (hw : w ∈ cyc c l z) (k : ℕ) :
    (f c)^[k * l] w = w ∧ HasDerivAt (f c)^[k * l] (m ^ k) w := by
  have hw' := h.fix_of_mem hw
  have e : (f c)^[k * l] = ((f c)^[l])^[k] := by rw [mul_comm, Function.iterate_mul]
  rw [e]
  exact ⟨Function.iterate_fixed hw' k, (h.hasDerivAt hm hw).iterate _ hw' k⟩

lemma iterate_ne_id (c : ℂ) {n : ℕ} (hn : 0 < n) {Y : Set ℂ} (hY : IsOpen Y) (hne : Y.Nonempty)
    (h : ∀ y ∈ Y, (f c)^[n] y = y) : False := by
  obtain ⟨y,hy⟩ := hne
  have hd : Differentiable ℂ (f c)^[n] := (differentiable_f c).iterate n
  have he := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := y) (fun z _ => hd.analyticAt z) (g := id)
    (fun z _ => differentiable_id.analyticAt z) (by filter_upwards [hY.mem_nhds hy] with z hz using h z hz)
  have h0 : cycleMultiplier D.val c 0 n=0 := (cycleMultiplier_eq_zero_iff D.two_le _ _ _).2 ⟨0,hn,rfl⟩
  have h1 : cycleMultiplier D.val c 0 n=1 := by
    rw [← deriv_iterate_eq_cycleMultiplier]
    change deriv (f c)^[n] 0=1
    rw [he];exact (hasDerivAt_id (0:ℂ)).deriv
  exact zero_ne_one (h0.symm.trans h1)

/-! ## The estimate in a general domain -/

/-- Schwarz lemma for `ℍ → D(0,R)`. -/
lemma half_disk {q : ℍ → ℂ} (hq : Hol q) {R : ℝ} (hR : 0 < R) (hm : ∀ z, ‖q z‖ < R) {a z : ℍ} (ha : ‖q a‖ ≤ R / 4)
    (hz : dist z a ≤ 1 / 20) : ‖q z‖ < R / 2 := by
  have hu : ‖ycay a z‖ < 1 / 5 := by
    rw [norm_ycay, Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos _)]
    have h1 : Real.sinh (dist z a / 2) ≤ Real.sinh (1 / 40) := Real.sinh_le_sinh.2 (by linarith)
    have h2 := Real.one_le_cosh (dist z a / 2)
    have h3 : Real.sinh (1 / 40) < 1 / 5 := by
      rw [Real.sinh_eq]
      have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 40) (by norm_num) (by norm_num)
      have e : (1 : ℝ) / (1 - 1 / 40) ≤ 1.03 := by norm_num
      have := Real.add_one_le_exp (-(1 / 40) : ℝ)
      linarith
    nlinarith
  set H : ℂ → ℂ := fun u => q (UpperHalfPlane.ofComplex (cay a u))
  have hH : DifferentiableOn ℂ H (ball 0 1) := fun u hu => by
    have h1 : ‖u‖ < 1 := by simpa using hu
    have := (hq ⟨cay a u, cay_im a h1⟩).comp u (diff_cay a h1)
    exact this.differentiableWithinAt
  have h0 : H 0 = q a := by simp [H, cay_zero]
  have h1 : MapsTo H (ball 0 1) (closedBall (H 0) (5 / 4 * R)) := fun u _ => by
    rw [mem_closedBall_iff_norm, h0]
    calc _ ≤ ‖H u‖ + ‖q a‖ := norm_sub_le _ _
      _ ≤ R + R / 4 := add_le_add (hm _).le ha
      _ = _ := by ring
  have h2 := dist_le_div_mul_dist_of_mapsTo_ball (z := ycay a z) hH h1
    (by rw [mem_ball_zero_iff]; linarith)
  have h3 : H (ycay a z) = q z := by simp only [H, cay_ycay, UpperHalfPlane.ofComplex_apply]
  rw [h3, h0, dist_eq_norm, dist_zero_right] at h2
  have h4 : ‖q z‖ ≤ ‖q z - q a‖ + ‖q a‖ := by simpa using norm_add_le (q z - q a) (q a)
  have h5 : 5 / 4 * R / 1 * ‖ycay a z‖ < 5 / 4 * R / 1 * (1 / 5) := by gcongr
  linarith

/-- The multiplier of a cycle in the complement of `Y` is at least `1` in modulus. -/
lemma one_le_norm {Y : Set ℂ} {p : ℍ → ℂ} (hc : c ∉ Y) (hY : ∀ z, f c z ∈ Y → z ∈ Y) (h : IsCycle c l z m)
    (hm : m ≠ 0) (hp : Cusp Y z p) : 1 ≤ ‖m‖ := by
  have hz : z ∈ cyc c l z := h.mem 0
  obtain ⟨J, V, hJ, hV⟩ := hp.exists_invL hc hY (h.fix_of_mem hz) (h.hasDerivAt hm hz) hm
  have := hJ.re 0 (mem_ball_self one_pos)
  rw [hV, neg_re, log_re, norm_inv, Real.log_inv, neg_neg] at this
  by_contra hcon
  exact absurd (Real.log_neg (norm_pos_iff.2 hm) (not_le.1 hcon)) (not_lt.2 this)

/-- The area argument for a cycle in the complement of `Y`: the core of Lemma A.6(a),(b). -/
theorem core (hU : CuspUniformization) {Y : Set ℂ} (hYo : IsOpen Y) (hYc : IsConnected Y) (hc : c ∉ Y)
    (hY : ∀ z, f c z ∈ Y → z ∈ Y) (h : IsCycle c l z m) (hm : m ≠ 0) (hZ : ∀ w ∈ cyc c l z, w ∉ Y)
    (hZi : ∀ w ∈ cyc c l z, ∀ᶠ y in 𝓝[≠] w, y ∈ Y) (hb : ∀ w ∈ cyc c l z, ∃ b, b ≠ w ∧ b ∉ Y)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hmk : ‖1 - (m ^ k)⁻¹‖ ≤ δ)
    {p₀ : ℍ → ℂ} (h₀ : Cov Y p₀) :
    ∃ E : Set ℍ, MeasurableSet E ∧ InjOn p₀ E ∧ ENNReal.ofReal (l / (104000 * δ)) ≤ volume E ∧
      ∀ R : ℝ, 0 < R → (∀ y ∈ Y, ‖y‖ < R) → (∀ y, f c y ∈ Y → ‖y‖ ≤ R / 4) → ∀ x ∈ E, ‖p₀ x‖ < R / 2 := by
  have hmk0 : m ^ k ≠ 0 := pow_ne_zero _ hm
  have key : ∀ w ∈ cyc c l z, ∃ (p : ℍ → ℂ) (J : ℍ → ℍ) (V : ℂ → ℂ), Cusp Y w p ∧ InvL (f c)^[k * l] p J V ∧
      V 0 = -log (m ^ k)⁻¹ := fun w hw => by
    obtain ⟨p, hp⟩ := hU Y w hYo hYc (hZ w hw) (hZi w hw) (hb w hw)
    obtain ⟨e1, e2⟩ := h.hasDerivAt_mul hm hw k
    obtain ⟨J, V, hJ, hV⟩ := hp.exists_invL hc hY e1 e2 hmk0
    exact ⟨p, J, V, hp, hJ, hV⟩
  choose! p J V hp hJ hV using key
  have hn : 0 < k * l := Nat.mul_pos hk h.pos
  have hne : ∀ w ∈ cyc c l z, ∃ z, J w z ≠ z := fun w hw => by
    by_contra hcon
    push Not at hcon
    refine iterate_ne_id c hn hYo hYc.nonempty fun y hy => ?_
    obtain ⟨x, rfl⟩ := (hp w hw).surj y hy
    have := (hJ w hw).lift x
    rwa [hcon] at this
  have hV0 : ∀ w ∈ cyc c l z, ‖V w 0‖ ≤ 2 * δ := fun w hw => by
    rw [hV w hw, norm_neg]
    have e1 : ‖(m ^ k)⁻¹ - 1‖ ≤ δ := by rwa [norm_sub_rev]
    have := Complex.norm_log_one_add_half_le_self (z := (m ^ k)⁻¹ - 1) (e1.trans hδ2)
    rw [add_sub_cancel] at this
    linarith
  obtain ⟨E, hE1, hE2, hE3, hE4⟩ := embedded_area h₀ ((differentiable_f c).iterate (k * l)) hp hJ hne hδ hV0
  rw [h.card] at hE3
  refine ⟨E, hE1, hE2, hE3, fun R hR hYR hYR' x hx => ?_⟩
  obtain ⟨w, hw, z', hz', e⟩ := hE4 x hx
  rw [e]
  refine half_disk (hp w hw).hol hR (fun z => hYR _ ((hp w hw).maps z)) (a := J w z') ?_
    ((hJ w hw).move hδ hz' 0 (by rw [vert_zero, dist_self]; norm_num))
  have e2 := (hJ w hw).lift z'
  obtain ⟨n, hn'⟩ : ∃ n, k * l = n + 1 := ⟨k * l - 1, by lia⟩
  rw [hn'] at e2
  have hmem : ∀ i w, (f c)^[i] w ∈ Y → w ∈ Y := by
    intro i; induction i with
    | zero => exact fun w hw => hw
    | succ i hi => exact fun w hw => hY _ (hi _ (by rwa [Function.iterate_succ_apply] at hw))
  rw [Function.iterate_succ_apply] at e2
  exact hYR' _ (hmem n _ (by rw [e2]; exact (hp w hw).maps z'))

/-! ## Finite sets of punctures -/

lemma isConnected_compl_finset (S : Finset ℂ) : IsConnected ((S : Set ℂ)ᶜ) :=
  S.countable_toSet.isConnected_compl_of_one_lt_rank (by rw [rank_real_complex]; norm_num)

lemma eventually_compl_finset (S : Finset ℂ) (w : ℂ) : ∀ᶠ y in 𝓝[≠] w, y ∈ ((S : Set ℂ)ᶜ) := by
  have h1 : IsClosed ((S : Set ℂ) \ {w}) := (S.finite_toSet.subset sdiff_subset).isClosed
  have h2 : ((S : Set ℂ) \ {w})ᶜ ∈ 𝓝 w := h1.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with y hy hyw hyS
  exact hy ⟨hyS, hyw⟩

/-- Estimate for a finite forward invariant set that contains the critical value and the cycle. -/
theorem est_finite (hU : CuspUniformization) (hGB : GaussBonnet) {S : Finset ℂ} (hcS : c ∈ S)
    (hS : ∀ z ∈ S, f c z ∈ S) (h : IsCycle c l z m) (hm : m ≠ 0) (hZ : cyc c l z ⊆ S) (hS2 : 2 ≤ S.card)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hmk : ‖1 - (m ^ k)⁻¹‖ ≤ δ) :
    l / (104000 * δ) ≤ 2 * π * (S.card - 1) := by
  have hYo : IsOpen ((S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  have hb : ∀ w, ∃ b, b ≠ w ∧ b ∉ ((S : Set ℂ)ᶜ) := fun w => by
    obtain ⟨b, hb, hbw⟩ := Finset.exists_mem_ne (by lia : 1 < S.card) w
    exact ⟨b, hbw, by simpa using hb⟩
  have hz : z ∈ cyc c l z := h.mem 0
  obtain ⟨p₀, h₀⟩ := hU _ z hYo (isConnected_compl_finset S) (by simpa using hZ hz)
    (eventually_compl_finset S z) (hb z)
  obtain ⟨E, h1, h2, h3, -⟩ := core hU hYo (isConnected_compl_finset S) (by simpa using hcS)
    (fun z hz hzS => hz (hS z hzS)) h hm (fun w hw => by simpa using hZ hw)
    (fun w _ => eventually_compl_finset S w) (fun w _ => hb w) hk hδ hδ2 hmk h₀.toCov
  have h4 := h3.trans (hGB S hS2 p₀ h₀.toCov E h1 h2)
  have h5 : (2 : ℝ) ≤ S.card := by exact_mod_cast hS2
  exact (ENNReal.ofReal_le_ofReal_iff (by have := Real.pi_pos; nlinarith [mul_pos this (by linarith : (0:ℝ) < S.card - 1)])).1 h4

end

/-! ## Actual uniform repelling gap at superattracting centers -/

/-- A fixed numerical inverse-power separation at any genuine
superattracting center. The area bound uses at most the p critical
orbit punctures and p repelling cycle punctures, and hence the period
cancels exactly. No Diophantine constant depends on the period. -/
theorem actual_center_inverse_power_separation (hU : CuspUniformization) (hGB : GaussBonnet)
    {c z : ℂ} {p : ℕ} (hc : IsCenter D.val c p)
    (hz : ExactPeriodicPoint D.val c z p)
    (hm : 1<‖cycleMultiplier D.val c z p‖) {k : ℕ} (hk : 0<k) :
    1/(500000*Real.pi)≤‖1-(cycleMultiplier D.val c z p^k)⁻¹‖ := by
  classical
  let m := cycleMultiplier D.val c z p
  have hm0 : m≠0 := norm_ne_zero_iff.1 ((by norm_num : (0:ℝ)<1).trans hm).ne'
  have hcC : IsCycle c p 0 (cycleMultiplier D.val c 0 p) := ⟨hc.1,hc.2,deriv_iterate_eq_cycleMultiplier _ _ _ _⟩
  have hzC : IsCycle c p z m := ⟨hz.1,hz.2,deriv_iterate_eq_cycleMultiplier _ _ _ _⟩
  let S := cyc c p 0∪cyc c p z
  have hcS : c∈S := by
    have hh := Finset.mem_union_left (cyc c p z) (hcC.mem 1)
    change (f c)^[1] 0∈S at hh
    have h0 : (f c)^[1] 0=c := by simp [f,criticalIter,zero_pow (show D.val≠0 by have := D.two_le;omega)]
    rwa [h0] at hh
  have hS : ∀ w∈S,f c w∈S := by
    intro w hw
    rcases Finset.mem_union.1 hw with ho | hz'
    · exact Finset.mem_union_left _ (hcC.maps ho)
    · exact Finset.mem_union_right _ (hzC.maps hz')
  have hZ : cyc c p z⊆S := Finset.subset_union_right
  have hz0 : z≠0 := by
    intro he
    have hzero : cycleMultiplier D.val c z p=0 := (cycleMultiplier_eq_zero_iff D.two_le _ _ _).2 ⟨0,hz.1,he⟩
    rw [hzero,norm_zero] at hm
    norm_num at hm
  have hS2 : 2≤S.card := by
    have hs : ({0,z}:Finset ℂ)⊆S := by
      intro w hw
      rcases Finset.mem_insert.1 hw with h | h
      · subst w;exact Finset.mem_union_left _ (hcC.mem 0)
      · rw [Finset.mem_singleton] at h
        subst w;exact Finset.mem_union_right _ (hzC.mem 0)
    calc
      2=({0,z}:Finset ℂ).card := (Finset.card_pair (Ne.symm hz0)).symm
      _≤S.card := Finset.card_le_card hs
  have hcard : S.card≤2*p := by
    have h := Finset.card_union_le (cyc c p 0) (cyc c p z)
    rw [hcC.card,hzC.card] at h
    unfold S
    omega
  let δ := 1/(500000*Real.pi)
  have hδ : 0<δ := by unfold δ;positivity
  have hδ2 : δ≤1/2 := by unfold δ;rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith [Real.pi_gt_three]
  by_contra! hsmall
  have hArea := est_finite hU hGB hcS hS hzC hm0 hZ hS2 hk hδ hδ2 hsmall.le
  have hcardR : (S.card:ℝ)≤2*(p:ℝ) := by exact_mod_cast hcard
  have hP : 0<(p:ℝ) := Nat.cast_pos.2 hc.1
  have hArea' : (p:ℝ)/(104000*δ)≤4*Real.pi*(p:ℝ) := hArea.trans (by nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left (show (S.card:ℝ)-1≤2*(p:ℝ) by linarith) (show 0≤2*Real.pi by positivity)])
  have hn : (104000:ℝ)*δ≠0 := (mul_pos (by norm_num) hδ).ne'
  rw [div_le_iff₀ (mul_pos (by norm_num) hδ)] at hArea'
  have hCancel : 1≤4*Real.pi*(104000*δ) := (mul_le_mul_iff_of_pos_left hP).1 (by nlinarith)
  unfold δ at hCancel
  have he : 4*Real.pi*(104000*(1/(500000*Real.pi)))=416000/500000 := by field_simp [Real.pi_ne_zero];norm_num
  rw [he] at hCancel
  norm_num at hCancel

/- Uniform actual repelling multiplier gap at superattracting centers
of every unicritical degree d≥2, from the two classical cusp
uniformization/Gauss-Bonnet theorems. Compactness of the unit circle
converts the inverse-power separation to a positive modulus gap. In
particular the constant depends on neither period nor degree. -/
omit D in
theorem actual_uniform_repelling_center_gap (hU : CuspUniformization) (hGB : GaussBonnet) :
    ∃ η : ℝ,0<η ∧ ∀ d p : ℕ,2≤d → ∀ c z : ℂ,
      IsCenter d c p → ExactPeriodicPoint d c z p →
      1<‖cycleMultiplier d c z p‖ → 1+η≤‖cycleMultiplier d c z p‖ := by
  let A : Set ℂ := {m | ∃ d p : ℕ,2≤d ∧ ∃ c z : ℂ,IsCenter d c p ∧ ExactPeriodicPoint d c z p ∧
    1<‖m‖ ∧ m=cycleMultiplier d c z p}
  let δ := 1/(500000*Real.pi)
  have hδ : 0<δ := by unfold δ;positivity
  have hSep : ∀ m∈A,∀ k : ℕ,0<k → δ≤‖1-(m^k)⁻¹‖ := by
    rintro m ⟨d,p,hd,c,z,hc,hz,hm,rfl⟩ k hk
    let _ : DynamicsDegree := ⟨d,hd⟩
    exact actual_center_inverse_power_separation hU hGB hc hz hm hk
  have hA : ∀ m∈A,1<‖m‖ := by rintro _ ⟨d,p,hd,c,z,hc,hz,hm,he⟩;exact hm
  have hAclosed : ∀ m∈closure A,1≤‖m‖ :=
    fun m hm=>closure_minimal (fun w hw=>(hA w hw).le) (isClosed_le continuous_const continuous_norm) hm
  have hNoUnit : ∀ m∈closure A,‖m‖≠1 := by
    intro m hm hunit
    have hm0 : m≠0 := by intro he;rw [he,norm_zero] at hunit;norm_num at hunit
    obtain ⟨k,hk,hclose⟩ := GeneralMultibrot.RayHarnack.exists_pow_near_one hunit hδ
    have hpow : m^k≠0 := pow_ne_zero _ hm0
    have he : 1-(m^k)⁻¹=(m^k-1)*(m^k)⁻¹ := by field_simp
    have hclose' : ‖1-(m^k)⁻¹‖<δ := by
      rw [he,norm_mul,norm_inv,norm_pow,hunit,one_pow,inv_one,mul_one]
      exact hclose
    have hcont : ContinuousAt (fun x : ℂ=>‖1-(x^k)⁻¹‖) m :=
      (continuousAt_const.sub ((continuous_id.pow k).continuousAt.inv₀ hpow)).norm
    have hnear := hcont.eventually_lt continuousAt_const hclose'
    obtain ⟨x,hxn,hx⟩ := mem_closure_iff_nhds.1 hm _ hnear
    exact (not_le_of_gt hxn) (hSep x hx k hk)
  let B := closure A∩closedBall (0:ℂ) 2
  have hB : IsCompact B := isCompact_closedBall _ _ |>.inter_left isClosed_closure
  by_cases hBne : B.Nonempty
  · obtain ⟨m,hm,hmin⟩ := hB.exists_isMinOn hBne continuous_norm.continuousOn
    have hml : 1<‖m‖ := lt_of_le_of_ne (hAclosed m hm.1) (Ne.symm (hNoUnit m hm.1))
    let η := min (1:ℝ) (‖m‖-1)
    have hη : 0<η := lt_min one_pos (sub_pos.2 hml)
    refine ⟨η,hη,?_⟩
    intro d p hd c z hc hz hrep
    let u := cycleMultiplier d c z p
    have hu : u∈A := ⟨d,p,hd,c,z,hc,hz,hrep,rfl⟩
    by_cases hb : ‖u‖≤2
    · have h := hmin (show u∈B from ⟨subset_closure hu,mem_closedBall_zero_iff.2 hb⟩)
      change ‖m‖≤‖u‖ at h
      have hηm : η≤‖m‖-1 := min_le_right _ _
      change 1+η≤‖u‖
      linarith
    · have hη1 : η≤1 := min_le_left _ _
      change 1+η≤‖u‖
      linarith
  · refine ⟨1,one_pos,?_⟩
    intro d p hd c z hc hz hrep
    let u := cycleMultiplier d c z p
    have hu : u∈A := ⟨d,p,hd,c,z,hc,hz,hrep,rfl⟩
    by_contra! h
    exact hBne ⟨u,subset_closure hu,mem_closedBall_zero_iff.2 (by linarith)⟩

/- Uniform bounded holomorphic extension about every actual
multiplier-one boundary sheet in fixed degree, reduced to only the
uniform exterior-near-one multiplier noncriticality theorem and the
two classical cusp geometry facts. The actual center gap, omission,
degree-sensitive power collar, ramified monodromy and distortion were
proved above and in the checked dependent modules. -/
omit D in
theorem actual_uniform_neutral_bounded_extension
    (hU : CuspUniformization) (hGB : GaussBonnet) {d : ℕ} (hd : 2≤d)
    (hNoncrit : ∃ R : ℝ,0<R ∧ ∀ n : ℕ,0<n →
      ∀ v∈GeneralMultibrot.UnboundedMarkedMultiplierCover.exactMarkedLocus d n (ball (1:ℂ) R\{1}),
      ∀ γ : ℂ→ℂ,γ v.1=v.2→AnalyticAt ℂ γ v.1 →
      (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0) :
    ∃ R r K : ℝ,0<R ∧ 0<r ∧ 0<K ∧
      ∀ n : ℕ,∀ c : ℂ,c∈attractingPeriodLocus d n →
      ∀ A : HyperbolicMultiplierChart d n c,∃ F : ℂ→ℂ,
        ContinuousOn F (closedBall (0:ℂ) 1) ∧ EqOn F A.ψ (ball (0:ℂ) 1) ∧
        ∀ ζ : ℂ,‖ζ‖=1→ζ^(d-1)=1→∃ P : ℂ→ℂ,
        AnalyticOnNhd ℂ P (ball 1 R) ∧ P 1=F ζ ∧
        EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ (ball ζ r∩ball 0 1) ∧
        ∀ μ : ℂ,‖μ-1‖≤R/2→‖P μ-A.ψ 0‖≤‖deriv A.ψ 0‖*K := by
  obtain ⟨η,hη,hGap⟩ := actual_uniform_repelling_center_gap hU hGB
  obtain ⟨R0,hR0,hN⟩ := hNoncrit
  let E := Real.exp (Real.log (1+η)/3)
  have hE : 1<E := Real.one_lt_exp_iff.2 (div_pos (Real.log_pos (by linarith)) (by norm_num))
  let R := min R0 (min (1/2:ℝ) (E-1))
  have hR : 0<R := lt_min hR0 (lt_min (by norm_num) (sub_pos.2 hE))
  have hRsmall : R≤1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hRgap : 1+R≤E := by have h := (min_le_right R0 _).trans (min_le_right (1/2:ℝ) (E-1));linarith
  let r := min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
  let δ := min (1/4:ℝ) (R/(8*(((d-1:ℕ):ℝ)*2^(d-1))))
  let B := Real.exp (((2-δ)/δ)*(1-Real.log (1/4:ℝ)))
  let K := Real.exp (5*(1+Real.log B-Real.log (1/8:ℝ)))
  have hDen : 0<((d-1:ℕ):ℝ)*2^(d-1) := by have hh : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 (by omega);positivity
  have hr : 0<r := lt_min (by norm_num) (div_pos hR hDen)
  have hK : 0<K := Real.exp_pos _
  refine ⟨R,r,K,hR,hr,hK,?_⟩
  intro n c hc A
  obtain ⟨F,hF,hEq,_,hfront,_⟩ := A.continuous_closedDisk_extension hd hc
  have hn : 0<n := by obtain ⟨z,hz,_⟩ := hc;exact hz.1
  refine ⟨F,hF,hEq,?_⟩
  intro ζ hζ hζpow
  have hRoot : F ζ∉connectedComponentIn (hyperbolicLocus d) c := by
    have hh : F ζ∈frontier (connectedComponentIn (hyperbolicLocus d) c) := by rw [← hfront];exact ⟨ζ,by rwa [mem_sphere,dist_zero_right],rfl⟩
    rw [frontier, (isOpen_hyperbolicComponent d c).interior_eq] at hh
    exact hh.2
  have hCenter : ∀ z : ℂ,ExactPeriodicPoint d (A.ψ 0) z n →
      1<‖cycleMultiplier d (A.ψ 0) z n‖→1+η≤‖cycleMultiplier d (A.ψ 0) z n‖ :=
    fun z hz h=>hGap d n hd (A.ψ 0) z (A.ψ_zero.symm ▸ A.center_exact) hz h
  have hcrit : ∀ v∈GeneralMultibrot.UnboundedMarkedMultiplierCover.exactMarkedLocus d n (ball (1:ℂ) R\{1}),
      ∀ γ : ℂ→ℂ,γ v.1=v.2→AnalyticAt ℂ γ v.1 →
      (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0 := by
    intro v hv
    exact hN n hn v ⟨hv.1,ball_subset_ball (min_le_left _ _) hv.2.1,hv.2.2⟩
  exact UnboundedCenterOmission.actual_neutral_component_chart_bounded_extension hd hc A hη hR hRsmall hRgap hCenter hF hEq hζ hζpow hRoot hcrit

end GeneralMultibrot.UnboundedFiniteOrbitArea
