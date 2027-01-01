/- Degree-neutral source by Kaarel Kurik, mandelbrot-mlc, Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; Passage.lean lines 1327-1916.
Explicit general family of analytic returns, not a quadratic identity. -/
module
public import GeneralMultibrot.PassageEstimate

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory Function
open scoped Real Interval
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false

namespace GeneralMultibrot.Passage
/-! ## Incoming and outgoing coordinates -/

namespace Comp
variable (c : Comp)

/-- `A_j(P)`, the integral of `ω` from `u_j` to `P` along the segment, which lies in the convex set
`u_j + e_j 𝒩` when `P` does. By `Est.segInt_eq` the integral does not depend on the path there. -/
noncomputable def A (j : ℕ) (v P : ℂ) : ℂ := segInt (om (c.F v)) (c.u j v) P
/-- `b_j(P) = -A_j(P) - 2j`. -/
noncomputable def b (j : ℕ) (v P : ℂ) : ℂ := -c.A j v P - 2 * j
/-- `A_j(x) = A_j(u_j + e_j x)`. -/
noncomputable def Ax (j : ℕ) (v x : ℂ) : ℂ := c.A j v (c.ch j v x)
/-- `b_j(x) = b_j(u_j + e_j x)`. -/
noncomputable def bx (j : ℕ) (v x : ℂ) : ℂ := c.b j v (c.ch j v x)

lemma ch_deriv (j : ℕ) (v x : ℂ) : HasDerivAt (c.ch j v) (c.e j v) x := by
  have := ((hasDerivAt_id x).const_mul (c.e j v)).const_add (c.u j v)
  rw [mul_one] at this
  exact this

end Comp

lemma E_deriv (x : ℂ) : HasDerivAt E (2 * π * I * exp (-(2 * π * I * x))) x := by
  unfold E
  have := (((hasDerivAt_id x).const_mul (2 * π * I : ℂ)).neg.cexp).const_sub 1
  refine this.congr_deriv ?_
  simp; ring

/-- The basic estimates at one turn, for one component and one parameter. -/
structure Est (c : Comp) (j : ℕ) (v : ℂ) (δ : ℝ) : Prop where
  diff : Differentiable ℂ (c.F v)
  he : c.e j v ≠ 0
  hD : ∀ x : ℂ, ‖x‖ ≤ 1 → ‖c.D j v x‖ ≤ C0 / j
  hD0 : ∀ x ∈ Nn', c.D j v x ≠ 0
  hom : ∀ x ∈ Nn, ‖-(c.e j v * om (c.F v) (c.ch j v x)) / j - 2 * π * I * exp (-(2 * π * I * x))‖
    ≤ C2 * ‖j * v‖ + δ

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

lemma exists_est {δ : ℝ} (hδ : 0 < δ) : ∃ k₀ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ i, k₀ ≤ (S i).k → ∀ j : ℕ, J₀ ≤ j →
    ∀ v : ℂ, ‖j * v‖ ≤ 2 * cw → ‖v‖ < r ∧ Est (S i) j v δ := by
  obtain ⟨hc0, hc1, hC1, hg, hc2, -⟩ := cw_spec
  have hm := m0_pos
  have hm1 := m0_le
  set δ' := min (m0 / 4) (m0 ^ 2 * δ / 4) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  obtain ⟨k₀, J₁, hJ₁, h1⟩ := prop_16_5a H Real.pi_pos (by linarith [Real.pi_pos]) 1 hδ'0
  obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (16 * C0 / (m0 * δ))
  refine ⟨k₀, max J₁ J₂, hJ₁.trans (le_max_left _ _), fun i hi j hj v hv => ?_⟩
  obtain ⟨hvr, he, h2⟩ := h1 i hi j ((le_max_left _ _).trans hj) v
    (by linarith [Real.pi_gt_three])
  refine ⟨hvr, ?_⟩
  have hdF := F_diff H i hvr
  have hjpos : (0 : ℝ) < j := by
    have : 1 ≤ j := hJ₁.trans ((le_max_left _ _).trans hj)
    exact_mod_cast this
  have hjne : (j : ℂ) ≠ 0 := by exact_mod_cast hjpos.ne'
  set a := (j : ℂ) * v with ha
  have hCa : C1 * ‖a‖ ≤ m0 / 4 := by nlinarith [norm_nonneg a]
  have h3 : ∀ x : ℂ, ‖x‖ ≤ 1 → ‖j * (S i).D j v x - g 0 x‖ ≤ C1 * ‖a‖ + δ' := by
    intro x hx
    calc _ = ‖(j * (S i).D j v x - g a x) + (g a x - g 0 x)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith [h2 x hx, hg a hv x hx]
  have hDle : ∀ x : ℂ, ‖x‖ ≤ 1 → ‖(S i).D j v x‖ ≤ C0 / j := by
    intro x hx
    rw [le_div_iff₀ hjpos]
    have h4 := norm_le_norm_add_norm_sub' (j * (S i).D j v x) (g 0 x)
    rw [norm_mul, Complex.norm_natCast] at h4
    have h5 : ‖g 0 x‖ ≤ Real.exp (2 * π) := by
      rw [g_zero, norm_div, norm_neg, norm_tpi]
      exact (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans (norm_exp_le hx)
    have h6 := h3 x hx
    have h7 : δ' ≤ m0 / 4 := min_le_left _ _
    unfold C0; linarith
  have hlow : ∀ x ∈ Nn', m0 / 2 ≤ ‖j * (S i).D j v x‖ := by
    intro x hx
    have h4 := norm_g_zero hx
    have h5 := h3 x (by linarith [(Nn'_sub hx).1])
    have h6 := norm_le_norm_add_norm_sub (j * (S i).D j v x) (g 0 x)
    have h7 : δ' ≤ m0 / 4 := min_le_left _ _
    linarith
  have hD0 : ∀ x ∈ Nn', (S i).D j v x ≠ 0 := by
    intro x hx h0
    have := hlow x hx
    rw [h0, mul_zero, norm_zero] at this
    linarith
  refine ⟨hdF, he, hDle, hD0, fun x hx => ?_⟩
  -- the derivative of the displacement
  have hdD : ∀ x : ℂ, HasDerivAt ((S i).D j v) (deriv ((S i).F v) ((S i).ch j v x) - 1) x := by
    intro x
    have hc := (S i).ch_deriv j v x
    have := (((hdF _).hasDerivAt.comp x hc).sub hc).div_const ((S i).e j v)
    refine this.congr_deriv ?_
    field_simp
  have hx1 := hx
  have hxN' := Nn_sub hx
  set d := deriv ((S i).F v) ((S i).ch j v x) - 1 with hd
  have hdb : ‖d‖ ≤ 8 * C0 / j := by
    have h4 := cauchy isOpen_univ (f := (S i).D j v) (z := x) (r := 1 / 8) (M := C0 / j)
      (fun y _ => (hdD y).differentiableAt.differentiableWithinAt) (by norm_num) (subset_univ _)
      (fun w hw => hDle w (by linarith [(Nn'_sub (Nn_ball hx hw)).1]))
    rw [(hdD x).deriv] at h4
    refine h4.trans (le_of_eq ?_); ring
  have hDx := hD0 x hxN'
  set Dx := (S i).D j v x with hDxdef
  have hg0 : g 0 x ≠ 0 := norm_pos_iff.1 (hm.trans_le (norm_g_zero hxN'))
  have e1 : (S i).e j v * om ((S i).F v) ((S i).ch j v x) = (1 + d / 2) / Dx := by
    have h4 : (S i).F v ((S i).ch j v x) - (S i).ch j v x = (S i).e j v * Dx := by
      rw [hDxdef, Comp.D, mul_div_cancel₀ _ he]
    rw [om, h4, hd]; field_simp; ring
  have e2 : (2 * π * I * exp (-(2 * π * I * x)) : ℂ) = -(1 / g 0 x) := by
    rw [g_zero, Complex.exp_neg]
    have := Complex.exp_ne_zero (2 * π * I * x)
    have := tpi_ne
    field_simp
  have hjD : j * Dx ≠ 0 := mul_ne_zero hjne hDx
  have e3 : -((S i).e j v * om ((S i).F v) ((S i).ch j v x)) / j
      - 2 * π * I * exp (-(2 * π * I * x))
      = (j * Dx - g 0 x) / (j * Dx * g 0 x) - d / (2 * (j * Dx)) := by
    rw [e1, e2]; field_simp; ring
  rw [e3]
  have h4 := hlow x hxN'
  have h5 := norm_g_zero hxN'
  have h6 : ‖(j * Dx - g 0 x) / (j * Dx * g 0 x)‖ ≤ (C1 * ‖a‖ + δ') / (m0 ^ 2 / 2) := by
    rw [norm_div]
    refine div_le_div₀ (by positivity) (h3 x (Nn_norm hx)) (by positivity) ?_
    rw [norm_mul]
    calc m0 ^ 2 / 2 = m0 / 2 * m0 := by ring
      _ ≤ _ := mul_le_mul h4 h5 hm.le (norm_nonneg _)
  have h7 : ‖d / (2 * (j * Dx))‖ ≤ 8 * C0 / j / m0 := by
    rw [norm_div]
    refine div_le_div₀ (by have := C0_pos; positivity) hdb hm ?_
    rw [norm_mul]; norm_num; norm_num at h4; linarith
  have h8 : 8 * C0 / j / m0 ≤ δ / 2 := by
    have h9 : 16 * C0 / (m0 * δ) < j := hJ₂.trans_le (by exact_mod_cast (le_max_right _ _).trans hj)
    rw [div_lt_iff₀ (by positivity)] at h9
    rw [div_div, div_le_iff₀ (by positivity)]; linarith
  have h9 : (C1 * ‖a‖ + δ') / (m0 ^ 2 / 2) ≤ C2 * ‖a‖ + δ / 2 := by
    have h10 : δ' ≤ m0 ^ 2 * δ / 4 := min_le_right _ _
    rw [div_le_iff₀ (by positivity), C2]
    have : (2 * C1 / m0 ^ 2 * ‖a‖ + δ / 2) * (m0 ^ 2 / 2) = C1 * ‖a‖ + m0 ^ 2 * δ / 4 := by
      field_simp; ring
    rw [this]; linarith
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by linarith

end

namespace Est
variable {c : Comp} {j : ℕ} {v : ℂ} {δ : ℝ} (h : Est c j v δ)
include h

lemma ch_ne {x : ℂ} (hx : x ∈ Nn') : c.F v (c.ch j v x) ≠ c.ch j v x := by
  intro h0
  have := h.hD0 x hx
  rw [Comp.D, h0, sub_self, zero_div] at this
  exact this rfl

omit h in
/-- The convex set `u_j + e_j 𝒩`. -/
lemma image_convex : Convex ℝ (c.ch j v '' Nn) := by
  have h1 := (Nn_convex.linear_image (LinearMap.mulLeft ℝ (c.e j v))).translate (c.u j v)
  convert h1 using 1
  rw [image_image]; rfl

lemma pos_ch (x : ℂ) : (c.ch j v x - c.u j v) / c.e j v = x := by
  have := h.he
  rw [Comp.ch]; field_simp; ring

lemma ch_pos (z : ℂ) : c.ch j v ((z - c.u j v) / c.e j v) = z := by
  have := h.he
  rw [Comp.ch]; field_simp; ring

lemma image_open : IsOpen (c.ch j v '' Nn) := by
  have : c.ch j v '' Nn = (fun z => (z - c.u j v) / c.e j v) ⁻¹' Nn := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; simpa [h.pos_ch] using hx
    · intro hz; exact ⟨_, hz, h.ch_pos z⟩
  rw [this]; exact Nn_open.preimage (by fun_prop)

lemma om_diff : DifferentiableOn ℂ (om (c.F v)) (c.ch j v '' Nn) :=
  om_diffOn h.image_open h.diff.differentiableOn (by
    rintro _ ⟨x, hx, rfl⟩; exact h.ch_ne (Nn_sub hx))

lemma exists_prim : ∃ Φ : ℂ → ℂ, (∀ z ∈ c.ch j v '' Nn, HasDerivAt Φ (om (c.F v) z) z) ∧
    ∀ z ∈ c.ch j v '' Nn, ∀ w ∈ c.ch j v '' Nn, segInt (om (c.F v)) z w = Φ w - Φ z := by
  obtain ⟨Φ, hΦ⟩ := exists_primitive image_convex h.image_open h.om_diff
  exact ⟨Φ, hΦ, fun z hz w hw => segInt_eq image_convex h.om_diff.continuousOn hΦ hz hw⟩

omit h in
lemma ch_zero : c.ch j v 0 = c.u j v := by simp [Comp.ch]

omit h in
lemma u_mem : c.u j v ∈ c.ch j v '' Nn := ⟨0, zero_mem_Nn, ch_zero⟩

lemma Ax_deriv {x : ℂ} (hx : x ∈ Nn) :
    HasDerivAt (c.Ax j v) (c.e j v * om (c.F v) (c.ch j v x)) x := by
  obtain ⟨Φ, h1, h2⟩ := h.exists_prim
  have hc := c.ch_deriv j v x
  have h3 := ((h1 _ (mem_image_of_mem _ hx)).comp x hc).sub_const (Φ (c.u j v))
  refine (h3.congr_deriv (mul_comm _ _)).congr_of_eventuallyEq ?_
  filter_upwards [Nn_open.mem_nhds hx] with y hy
  exact h2 _ u_mem _ (mem_image_of_mem _ hy)

omit h in
lemma Ax_zero : c.Ax j v 0 = 0 := by
  rw [Comp.Ax, ch_zero, Comp.A, segInt]; simp

/-- Lemma 16.7(a) at one turn, for `A_j`. -/
lemma Ax_est {x : ℂ} (hx : x ∈ Nn) :
    ‖-c.Ax j v x / j - E x‖ ≤ C2 * ‖j * v‖ + δ := by
  have h1 : ∀ y ∈ Nn, HasDerivWithinAt (fun y => -c.Ax j v y / j - E y)
      (-(c.e j v * om (c.F v) (c.ch j v y)) / j - 2 * π * I * exp (-(2 * π * I * y))) Nn y :=
    fun y hy => (((h.Ax_deriv hy).fun_neg.div_const _).fun_sub (E_deriv y)).hasDerivWithinAt
  have h2 := Nn_convex.norm_image_sub_le_of_norm_hasDerivWithin_le h1 h.hom zero_mem_Nn hx
  have h3 : E 0 = 0 := by simp [E]
  have h4 : 0 ≤ C2 * ‖j * v‖ + δ := (norm_nonneg _).trans (h.hom 0 zero_mem_Nn)
  simp only [Ax_zero, h3, neg_zero, zero_div, sub_zero] at h2
  exact h2.trans (mul_le_of_le_one_right h4 (Nn_norm hx))

end Est

/-! ## Lemma 16.7 -/

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

/-- **Lemma 16.7(a)** of [Jas26b]: `F` has no fixed point in `u_j + e_j 𝒩'`, and on `𝒩`
`-A_j(x)/j = E(x) + O(j|v|) + o(1)`, with the derivative. The constant `C` and `c_ω` are absolute, and
the `o(1)` is a cutoff. -/
theorem lemma_16_7a : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ k₀ j₀ : ℕ, ∀ i, k₀ ≤ (S i).k →
    ∀ j : ℕ, j₀ ≤ j → ∀ v : ℂ, ‖j * v‖ ≤ 2 * cw →
      (∀ x ∈ Nn', (S i).F v ((S i).ch j v x) ≠ (S i).ch j v x) ∧
      ∀ x ∈ Nn, ‖-(S i).Ax j v x / j - E x‖ ≤ C * (j * ‖v‖) + δ ∧
        DifferentiableAt ℂ ((S i).Ax j v) x ∧
        ‖-deriv ((S i).Ax j v) x / j - deriv E x‖ ≤ C * (j * ‖v‖) + δ := by
  refine ⟨C2, C2_pos, fun δ hδ => ?_⟩
  obtain ⟨k₀, j₀, hj₀, h1⟩ := exists_est H hδ
  refine ⟨k₀, j₀, fun i hi j hj v hv => ?_⟩
  obtain ⟨-, h2⟩ := h1 i hi j hj v hv
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj₀.trans hj
  have e : (j : ℝ) * ‖v‖ = ‖j * v‖ := by rw [norm_mul, Complex.norm_natCast]
  rw [e]
  refine ⟨fun x hx => h2.ch_ne hx, fun x hx => ⟨h2.Ax_est hx,
    (h2.Ax_deriv hx).differentiableAt, ?_⟩⟩
  rw [(h2.Ax_deriv hx).deriv, (E_deriv x).deriv]
  exact h2.hom x hx

end

lemma exp_small {w : ℂ} (hw : ‖w‖ ≤ 1 / 50) : ‖exp (-(2 * π * I * w)) - 1‖ ≤ 1 / 5 := by
  have h1 : ‖-(2 * π * I * w)‖ ≤ 2 * 3.15 * (1 / 50) := by
    rw [norm_neg, norm_mul, norm_tpi]
    exact mul_le_mul (by linarith [Real.pi_lt_d2]) hw (norm_nonneg _) (by norm_num)
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := -(2 * π * I * w)) (h1.trans (by norm_num))
  have h3 := norm_le_norm_add_norm_sub' (exp (-(2 * π * I * w)) - 1) (-(2 * π * I * w))
  nlinarith [norm_nonneg (-(2 * π * I * w))]

namespace Est
variable {c : Comp} {j : ℕ} {v : ℂ} (h : Est c j v (1 / 400))
include h

lemma bx_deriv {x : ℂ} (hx : x ∈ Nn) :
    HasDerivAt (c.bx j v) (-(c.e j v * om (c.F v) (c.ch j v x))) x :=
  (h.Ax_deriv hx).fun_neg.sub_const _

omit h in
lemma small (hv : ‖j * v‖ ≤ 2 * cw) : C2 * ‖j * v‖ + 1 / 400 ≤ 1 / 200 := by
  have h1 := cw_spec.2.2.2.2.2
  have h2 := C2_pos
  have : C2 * ‖j * v‖ ≤ C2 * (2 * cw) := mul_le_mul_of_nonneg_left hv h2.le
  have h3 : C2 * (2 * cw) = 2 * cw * (2 * C1 / m0 ^ 2) := by rw [C2]; ring
  linarith

/-- `A_j` is close to `x ↦ -2πi j x` on `D(0, 1/50)`. -/
lemma Ax_incr (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {x y : ℂ} (hx : x ∈ ball (0 : ℂ) (1 / 50))
    (hy : y ∈ ball (0 : ℂ) (1 / 50)) :
    ‖c.Ax j v x - c.Ax j v y - (-(2 * π * I * j)) * (x - y)‖ ≤ ‖(-(2 * π * I * j) : ℂ)‖ / 2 * ‖x - y‖ := by
  have hsub : ball (0 : ℂ) (1 / 50) ⊆ Nn := (ball_subset_ball (by norm_num)).trans ball_zero_sub
  refine incr (convex_ball _ _) (fun z hz => h.Ax_deriv (hsub hz)) (fun z hz => ?_) hx hy
  have h1 := (h.hom z (hsub hz)).trans (small hv)
  have h2 := exp_small (w := z) (by rw [mem_ball_zero_iff] at hz; exact hz.le)
  have hjne : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  set a := c.e j v * om (c.F v) (c.ch j v z)
  have e : a - -(2 * π * I * j) = -(j * ((-a / j - 2 * π * I * exp (-(2 * π * I * z)))
      + 2 * π * I * (exp (-(2 * π * I * z)) - 1))) := by field_simp; ring
  have h3 : ‖(-a / j - 2 * π * I * exp (-(2 * π * I * z))) + 2 * π * I * (exp (-(2 * π * I * z)) - 1)‖
      ≤ 1 / 200 + 2 * π * (1 / 5) := by
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    rw [norm_mul, norm_tpi]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [e, norm_neg, norm_neg, norm_mul, norm_mul, norm_tpi, Complex.norm_natCast]
  nlinarith [Real.pi_gt_three]

/-- `b_j` is close to `x ↦ -2πi j x + const` on `D(-1/2, 1/50)`. -/
lemma bx_incr (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {x y : ℂ} (hx : x ∈ ball (-1 / 2 : ℂ) (1 / 50))
    (hy : y ∈ ball (-1 / 2 : ℂ) (1 / 50)) :
    ‖c.bx j v x - c.bx j v y - (-(2 * π * I * j)) * (x - y)‖ ≤ ‖(-(2 * π * I * j) : ℂ)‖ / 2 * ‖x - y‖ := by
  have hsub : ball (-1 / 2 : ℂ) (1 / 50) ⊆ Nn := (ball_subset_ball (by norm_num)).trans ball_half_sub
  refine incr (convex_ball _ _) (fun z hz => h.bx_deriv (hsub hz)) (fun z hz => ?_) hx hy
  have h1 := (h.hom z (hsub hz)).trans (small hv)
  have h2 := exp_small (w := z - (-1 / 2)) (by rw [mem_ball, dist_eq_norm] at hz; exact hz.le)
  have e0 : exp (-(2 * π * I * z)) = -exp (-(2 * π * I * (z - (-1 / 2)))) := by
    have : -(2 * π * I * (z - (-1 / 2)) : ℂ) = -(2 * π * I * z) - π * I := by ring
    rw [this, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  have hjne : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [e0] at h1
  set a := c.e j v * om (c.F v) (c.ch j v z)
  set q := exp (-(2 * π * I * (z - (-1 / 2))))
  have e : -a - -(2 * π * I * j) = j * ((-a / j - 2 * π * I * -q) - 2 * π * I * (q - 1)) := by
    field_simp; ring
  have h3 : ‖(-a / j - 2 * π * I * -q) - 2 * π * I * (q - 1)‖ ≤ 1 / 200 + 2 * π * (1 / 5) := by
    refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
    rw [norm_mul, norm_tpi]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [e, norm_neg, norm_mul, norm_mul, norm_tpi, Complex.norm_natCast]
  nlinarith [Real.pi_gt_three]

lemma bx_half (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) : ‖c.bx j v (-1 / 2)‖ ≤ j / 200 := by
  have h1 := (h.Ax_est (ball_half_sub (mem_ball_self (by norm_num)))).trans (small hv)
  have h2 : E (-1 / 2) = 2 := by
    have : -(2 * π * I * (-1 / 2) : ℂ) = π * I := by ring
    rw [E, this, Complex.exp_pi_mul_I]; norm_num
  have hjne : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have e : c.bx j v (-1 / 2) = j * (-c.Ax j v (-1 / 2) / j - E (-1 / 2)) := by
    rw [h2, Comp.bx, Comp.b, Comp.Ax]; field_simp
  rw [e, norm_mul, Complex.norm_natCast]
  calc _ ≤ (j : ℝ) * (1 / 200) := mul_le_mul_of_nonneg_left h1 hj.le
    _ = _ := by ring

omit h in
lemma norm_m : ‖(-(2 * π * I * j) : ℂ)‖ = 2 * π * j := by
  rw [norm_neg, norm_mul, norm_tpi, Complex.norm_natCast]

lemma exists_in (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {β : ℂ} (hβ : ‖β‖ < j / 100) :
    ∃ x ∈ ball (0 : ℂ) (1 / 200), c.Ax j v x = β := by
  have hsub : closedBall (0 : ℂ) (1 / 300) ⊆ ball 0 (1 / 50) := closedBall_subset_ball (by norm_num)
  obtain ⟨x, hx, hxβ⟩ := solve (f := c.Ax j v) (c := 0) (m := -(2 * π * I * j)) (β := β)
    (r := 1 / 300) (by norm_num) (by rw [← norm_pos_iff, norm_m]; positivity)
    (fun x hx y hy => h.Ax_incr hj hv (hsub hx) (hsub hy)) (by
      rw [Ax_zero, zero_sub, norm_neg, norm_m]; nlinarith [Real.pi_gt_d2])
  exact ⟨x, closedBall_subset_ball (by norm_num) hx, hxβ⟩

lemma exists_out (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {β : ℂ} (hβ : ‖β‖ < j / 100) :
    ∃ x ∈ ball (-1 / 2 : ℂ) (1 / 200), c.bx j v x = β := by
  have hsub : closedBall (-1 / 2 : ℂ) (49 / 10000) ⊆ ball (-1 / 2) (1 / 50) :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨x, hx, hxβ⟩ := solve (f := c.bx j v) (c := -1 / 2) (m := -(2 * π * I * j)) (β := β)
    (r := 49 / 10000) (by norm_num) (by rw [← norm_pos_iff, norm_m]; positivity)
    (fun x hx y hy => h.bx_incr hj hv (hsub hx) (hsub hy)) (by
      have h1 := norm_sub_le (c.bx j v (-1 / 2)) β
      have h2 := h.bx_half hj hv
      rw [norm_m]; nlinarith [Real.pi_gt_d2])
  exact ⟨x, closedBall_subset_ball (by norm_num) hx, hxβ⟩

lemma Ax_lips (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {x y : ℂ} (hx : x ∈ ball (0 : ℂ) (1 / 50))
    (hy : y ∈ ball (0 : ℂ) (1 / 50)) : π * j * ‖x - y‖ ≤ ‖c.Ax j v x - c.Ax j v y‖ ∧
      ‖c.Ax j v x - c.Ax j v y‖ ≤ 3 * π * j * ‖x - y‖ := by
  have := lips (h.Ax_incr hj hv hx hy)
  rw [norm_m] at this
  constructor
  · calc _ = _ := by ring
      _ ≤ _ := this.1
  · calc _ ≤ _ := this.2
      _ = _ := by ring

lemma bx_lips (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) {x y : ℂ} (hx : x ∈ ball (-1 / 2 : ℂ) (1 / 50))
    (hy : y ∈ ball (-1 / 2 : ℂ) (1 / 50)) : π * j * ‖x - y‖ ≤ ‖c.bx j v x - c.bx j v y‖ ∧
      ‖c.bx j v x - c.bx j v y‖ ≤ 3 * π * j * ‖x - y‖ := by
  have := lips (h.bx_incr hj hv hx hy)
  rw [norm_m] at this
  constructor
  · calc _ = _ := by ring
      _ ≤ _ := this.1
  · calc _ ≤ _ := this.2
      _ = _ := by ring

lemma Ax_inj (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) : InjOn (c.Ax j v) (ball 0 (1 / 50)) := by
  intro x hx y hy hxy
  have := (h.Ax_lips hj hv hx hy).1
  rw [hxy, sub_self, norm_zero] at this
  have h1 : 0 < π * j := by positivity
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (x - y)]))

lemma bx_inj (hj : (0 : ℝ) < j) (hv : ‖j * v‖ ≤ 2 * cw) : InjOn (c.bx j v) (ball (-1 / 2) (1 / 50)) := by
  intro x hx y hy hxy
  have := (h.bx_lips hj hv hx hy).1
  rw [hxy, sub_self, norm_zero] at this
  have h1 : 0 < π * j := by positivity
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (x - y)]))

end Est

/-- **Lemma 16.7(b), (c)** of [Jas26b], with `c'_ω = 1/100`. -/
theorem lemma_16_7bc {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r) :
    ∃ k₀ j₀ : ℕ, ∀ i, k₀ ≤ (S i).k → ∀ j : ℕ, j₀ ≤ j → ∀ v : ℂ, ‖j * v‖ ≤ 2 * cw →
      (InjOn ((S i).Ax j v) (ball 0 (1 / 50)) ∧ InjOn ((S i).bx j v) (ball (-1 / 2) (1 / 50)) ∧
      (∀ x ∈ ball (0 : ℂ) (1 / 50), ∀ y ∈ ball (0 : ℂ) (1 / 50),
        π * j * ‖x - y‖ ≤ ‖(S i).Ax j v x - (S i).Ax j v y‖ ∧
          ‖(S i).Ax j v x - (S i).Ax j v y‖ ≤ 3 * π * j * ‖x - y‖) ∧
      (∀ x ∈ ball (-1 / 2 : ℂ) (1 / 50), ∀ y ∈ ball (-1 / 2 : ℂ) (1 / 50),
        π * j * ‖x - y‖ ≤ ‖(S i).bx j v x - (S i).bx j v y‖ ∧
          ‖(S i).bx j v x - (S i).bx j v y‖ ≤ 3 * π * j * ‖x - y‖)) ∧
      (∀ β : ℂ, ‖β‖ < 1 / 100 * j → ∃! x, x ∈ ball (0 : ℂ) (1 / 200) ∧ (S i).Ax j v x = β) ∧
      (∀ b : ℂ, ‖b‖ < 1 / 100 * j → ∃! x, x ∈ ball (-1 / 2 : ℂ) (1 / 200) ∧ (S i).bx j v x = b) := by
  obtain ⟨k₀, j₀, hj₀, h1⟩ := exists_est H (δ := 1 / 400) (by norm_num)
  refine ⟨k₀, j₀, fun i hi j hj v hv => ?_⟩
  obtain ⟨-, h2⟩ := h1 i hi j hj v hv
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj₀.trans hj
  have s1 : ball (0 : ℂ) (1 / 200) ⊆ ball 0 (1 / 50) := ball_subset_ball (by norm_num)
  have s2 : ball (-1 / 2 : ℂ) (1 / 200) ⊆ ball (-1 / 2) (1 / 50) := ball_subset_ball (by norm_num)
  refine ⟨⟨h2.Ax_inj hjpos hv, h2.bx_inj hjpos hv, fun x hx y hy => h2.Ax_lips hjpos hv hx hy,
    fun x hx y hy => h2.bx_lips hjpos hv hx hy⟩, fun β hβ => ?_, fun β hβ => ?_⟩
  · obtain ⟨x, hx, hxβ⟩ := h2.exists_in hjpos hv (β := β) (by linarith)
    exact ⟨x, ⟨hx, hxβ⟩, fun y hy => h2.Ax_inj hjpos hv (s1 hy.1) (s1 hx) (hy.2.trans hxβ.symm)⟩
  · obtain ⟨x, hx, hxβ⟩ := h2.exists_out hjpos hv (β := β) (by linarith)
    exact ⟨x, ⟨hx, hxβ⟩, fun y hy => h2.bx_inj hjpos hv (s2 hy.1) (s2 hx) (hy.2.trans hxβ.symm)⟩

/-! ## Holomorphic dependence -/

lemma param_int {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {G : P × ℂ → ℂ} {p₀ : P}
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ G (p₀, (t : ℂ))) :
    DifferentiableAt ℂ (fun p => ∫ t in (0 : ℝ)..1, G (p, (t : ℂ))) p₀ := by
  have hK : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := p₀)
    (P := fun p t => AnalyticAt ℂ G (p, (t : ℂ))) (fun t ht => by
      have hc : ContinuousAt (fun z : P × ℝ => (z.1, (z.2 : ℂ))) (p₀, t) := by fun_prop
      exact hc.eventually (hG t ht).eventually_analyticAt)
  have hpair : ∀ (p : P) (t : ℝ), HasFDerivAt (fun p : P => (p, (t : ℂ)))
      (ContinuousLinearMap.inl ℂ P ℂ) p := fun p t => hasFDerivAt_prodMk_left p (t : ℂ)
  have hfd : ∀ (p : P) (t : ℝ), AnalyticAt ℂ G (p, (t : ℂ)) →
      HasFDerivAt (fun p => G (p, (t : ℂ))) ((fderiv ℂ G (p, (t : ℂ))).comp
        (ContinuousLinearMap.inl ℂ P ℂ)) p := fun p t h =>
    h.differentiableAt.hasFDerivAt.comp p (hpair p t)
  have hemb : Continuous (fun z : P × ℝ => (z.1, (z.2 : ℂ))) := by fun_prop
  refine (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ)
    (f := fun p (t : ℝ) => G (p, (t : ℂ))) h1 ?_ ?_ ?_).differentiableAt
  · rintro ⟨p, t⟩ ⟨hp, ht⟩
    rw [uIcc_of_le zero_le_one] at ht
    have h2 : ContinuousAt G (p, (t : ℂ)) := (hp t ht).continuousAt
    exact (ContinuousAt.comp (f := fun z : P × ℝ => (z.1, (z.2 : ℂ))) (x := (p, t)) h2
      hemb.continuousAt).continuousWithinAt
  · intro t ht p hp
    rw [uIcc_of_le zero_le_one] at ht
    exact (hfd p t (hp t ht)).differentiableAt.differentiableWithinAt
  · have h3 : ContinuousOn (fun z : P × ℝ => (fderiv ℂ G (z.1, (z.2 : ℂ))).comp
        (ContinuousLinearMap.inl ℂ P ℂ)) ({p | ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ G (p, (t : ℂ))}
          ×ˢ uIcc (0 : ℝ) 1) := by
      rintro ⟨p, t⟩ ⟨hp, ht⟩
      rw [uIcc_of_le zero_le_one] at ht
      have h2 : ContinuousAt (fderiv ℂ G) (p, (t : ℂ)) := (hp t ht).fderiv.continuousAt
      have h4 := ContinuousAt.comp (f := fun z : P × ℝ => (z.1, (z.2 : ℂ))) (x := (p, t)) h2
        hemb.continuousAt
      exact (h4.clm_comp continuousAt_const).continuousWithinAt
    refine h3.congr ?_
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    rw [uIcc_of_le zero_le_one] at ht
    exact (hfd p t (hp t ht)).fderiv

/-- A function with a lower Lipschitz bound has nonzero derivative. -/
lemma deriv_ne_of_low {f : ℂ → ℂ} {b x₀ : ℂ} {m : ℝ} (hm : 0 < m) (hf : HasDerivAt f b x₀)
    (hlow : ∀ᶠ y in 𝓝 x₀, m * ‖y - x₀‖ ≤ ‖f y - f x₀‖) : b ≠ 0 := by
  rintro rfl
  have h1 := (hasDerivAt_iff_isLittleO.1 hf).def (half_pos hm)
  have h2 : ∀ᶠ y in 𝓝 x₀, y = x₀ := by
    filter_upwards [h1, hlow] with y h3 h4
    simp only [smul_zero, sub_zero] at h3
    have : ‖y - x₀‖ ≤ 0 := by
      have h5 : m * ‖y - x₀‖ ≤ m / 2 * ‖y - x₀‖ := h4.trans h3
      nlinarith [norm_nonneg (y - x₀)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have h3 : ∀ᶠ y in 𝓝[≠] x₀, False := by
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h4 h5
    exact h5 h4
  exact (h3.exists).elim fun _ h => h

/-- The implicit function theorem in the form used here: a solution `x(p)` of `G(p, x(p)) = const`
is differentiable, when `G` is differentiable at the point and has a lower Lipschitz bound in `x`. -/
lemma implicit {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {G : P × ℂ → ℂ} {x : P → ℂ}
    {p₀ : P} {m : ℝ} (hm : 0 < m) (hG : DifferentiableAt ℂ G (p₀, x p₀))
    (hc : ∀ᶠ p in 𝓝 p₀, G (p, x p) = G (p₀, x p₀))
    (hlow : ∀ᶠ p in 𝓝 p₀, m * ‖x p - x p₀‖ ≤ ‖G (p, x p) - G (p, x p₀)‖)
    (hlow' : ∀ᶠ y in 𝓝 (x p₀), m * ‖y - x p₀‖ ≤ ‖G (p₀, y) - G (p₀, x p₀)‖) :
    DifferentiableAt ℂ x p₀ := by
  set L := fderiv ℂ G (p₀, x p₀) with hL
  have hL' : HasFDerivAt G L (p₀, x p₀) := hG.hasFDerivAt
  have hy : HasDerivAt (fun y => G (p₀, y)) (L (0, 1)) (x p₀) := by
    have := hL'.comp (x p₀) (hasFDerivAt_prodMk_right p₀ (x p₀))
    exact this.hasDerivAt.congr_deriv (by simp)
  have hb := deriv_ne_of_low hm hy hlow'
  set b := L (0, 1) with hbdef
  have hp : HasFDerivAt (fun p => G (p, x p₀)) (L.comp (ContinuousLinearMap.inl ℂ P ℂ)) p₀ :=
    hL'.comp p₀ (hasFDerivAt_prodMk_left p₀ (x p₀))
  -- `x` is Lipschitz at `p₀`
  have hO : (fun p => x p - x p₀) =O[𝓝 p₀] fun p => p - p₀ := by
    have h1 : (fun p => x p - x p₀) =O[𝓝 p₀] fun p => G (p, x p₀) - G (p₀, x p₀) := by
      refine Asymptotics.IsBigO.of_bound m⁻¹ ?_
      filter_upwards [hc, hlow] with p h2 h3
      rw [h2, norm_sub_rev (G (p₀, x p₀))] at h3
      rw [inv_mul_eq_div, le_div_iff₀ hm]; linarith
    exact h1.trans hp.isBigO_sub
  have hcont : Tendsto x (𝓝 p₀) (𝓝 (x p₀)) := by
    have h1 : Tendsto (fun p => p - p₀) (𝓝 p₀) (𝓝 0) := by
      have : ContinuousAt (fun p => p - p₀) p₀ := by fun_prop
      simpa [ContinuousAt] using this
    have h2 := (hO.trans_tendsto h1).add_const (x p₀)
    simpa using h2
  have ho : (fun p => L (p - p₀, x p - x p₀)) =o[𝓝 p₀] fun p => p - p₀ := by
    have h1 := (hasFDerivAt_iff_isLittleO.1 hL').comp_tendsto
      ((tendsto_id (α := P)).prodMk_nhds hcont)
    have h2 : (fun p => ((p, x p) : P × ℂ) - (p₀, x p₀)) =O[𝓝 p₀] fun p => p - p₀ :=
      Asymptotics.IsBigO.prod_left (Asymptotics.isBigO_refl _ _) hO
    have h3 := (h1.trans_isBigO h2).neg_left
    refine h3.congr' ?_ EventuallyEq.rfl
    filter_upwards [hc] with p h4
    simp only [Function.comp, id, h4, sub_self, zero_sub, neg_neg, Prod.mk_sub_mk]
  refine (?_ : HasFDerivAt x (-(b⁻¹ • L.comp (ContinuousLinearMap.inl ℂ P ℂ))) p₀).differentiableAt
  rw [hasFDerivAt_iff_isLittleO]
  refine (ho.const_mul_left b⁻¹).congr_left fun p => ?_
  have h1 : L (p - p₀, x p - x p₀) = L (p - p₀, 0) + (x p - x p₀) * b := by
    have : ((p - p₀, x p - x p₀) : P × ℂ) = (p - p₀, 0) + (x p - x p₀) • (0, 1) := by simp
    rw [this, map_add, map_smul, smul_eq_mul]
  rw [h1]
  simp only [_root_.neg_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
  field_simp; ring

section
variable {ι : Type*} {S : ι → Comp} {r : ℝ} (H : PassageHyp S r)
include H

/-- `A_j(P)` is holomorphic in `(v, P)`. -/
lemma A_joint (i : ι) {j : ℕ} {v z : ℂ} {δ : ℝ} (hv : ‖v‖ < r) (h : Est (S i) j v δ)
    (hz : z ∈ (S i).ch j v '' Nn) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => (S i).A j p.1 p.2) (v, z) := by
  have hv' : v ∈ ball (0 : ℂ) r := by simpa using hv
  set Fu : ℂ × ℂ → ℂ := fun p => (S i).F p.1 p.2 with hFu
  set G : (ℂ × ℂ) × ℂ → ℂ := fun q =>
    (fderiv ℂ Fu (q.1.1, (S i).u j q.1.1 + q.2 * (q.1.2 - (S i).u j q.1.1)) (0, 1) + 1) /
      (2 * (Fu (q.1.1, (S i).u j q.1.1 + q.2 * (q.1.2 - (S i).u j q.1.1))
        - ((S i).u j q.1.1 + q.2 * (q.1.2 - (S i).u j q.1.1)))) * (q.1.2 - (S i).u j q.1.1) with hG
  have key : DifferentiableAt ℂ (fun p : ℂ × ℂ => ∫ t in (0 : ℝ)..1, G (p, (t : ℂ))) (v, z) := by
    refine param_int fun t ht => ?_
    have hu : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => (S i).u j q.1.1) ((v, z), (t : ℂ)) :=
      AnalyticAt.comp (g := (S i).u j) (f := fun q : (ℂ × ℂ) × ℂ => q.1.1) (u_an H i j v hv')
        (analyticAt_fst.comp analyticAt_fst)
    have hz1 : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.1.2) ((v, z), (t : ℂ)) :=
      analyticAt_snd.comp analyticAt_fst
    have hv1 : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.1.1) ((v, z), (t : ℂ)) :=
      analyticAt_fst.comp analyticAt_fst
    have hd := hz1.sub hu
    have hpt := hu.add (analyticAt_snd.mul hd)
    have hpair := hv1.prod hpt
    have hmem : (S i).u j v + t * (z - (S i).u j v) ∈ (S i).ch j v '' Nn :=
      seg_mem Est.image_convex Est.u_mem hz ht
    obtain ⟨x, hx, hxe⟩ := hmem
    have hne := h.ch_ne (Nn_sub hx)
    rw [hxe] at hne
    have h1 : AnalyticAt ℂ Fu (v, (S i).u j v + t * (z - (S i).u j v)) :=
      H.analytic i (v, _) ⟨hv', mem_univ _⟩
    have h2 : AnalyticAt ℂ (fun p => fderiv ℂ Fu p (0, 1))
        (v, (S i).u j v + t * (z - (S i).u j v)) :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)).analyticAt _).comp h1.fderiv
    have h3 := AnalyticAt.comp (g := Fu)
      (f := fun q : (ℂ × ℂ) × ℂ => (q.1.1, (S i).u j q.1.1 + q.2 * (q.1.2 - (S i).u j q.1.1)))
      h1 hpair
    have h4 := AnalyticAt.comp (g := fun p => fderiv ℂ Fu p (0, 1))
      (f := fun q : (ℂ × ℂ) × ℂ => (q.1.1, (S i).u j q.1.1 + q.2 * (q.1.2 - (S i).u j q.1.1)))
      h2 hpair
    exact ((h4.add analyticAt_const).div (analyticAt_const.mul (h3.sub hpt))
      (mul_ne_zero two_ne_zero (sub_ne_zero.2 hne))).mul hd
  refine key.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (v, z), ‖p.1‖ < r :=
    (continuous_fst.norm.continuousAt (x := (v, z))).eventually_lt continuousAt_const hv
  filter_upwards [hev] with p hp
  rw [Comp.A, segInt]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h2 : ∀ w : ℂ, deriv ((S i).F p.1) w = fderiv ℂ Fu (p.1, w) (0, 1) := by
    intro w
    have h2 : DifferentiableAt ℂ Fu (p.1, w) :=
      (H.analytic i (p.1, w) ⟨by simpa using hp, mem_univ _⟩).differentiableAt
    have h3 : HasDerivAt ((S i).F p.1) (fderiv ℂ Fu (p.1, w) (0, 1)) w :=
      (h2.hasFDerivAt.comp w (hasFDerivAt_prodMk_right p.1 w)).hasDerivAt.congr_deriv (by simp)
    exact h3.deriv
  simp only [hG, om, h2, hFu]

end

end GeneralMultibrot.Passage
