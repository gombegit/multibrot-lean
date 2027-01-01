/- Degree-d adaptation of Kaarel Kurik (mandelbrot-mlc), Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; Collars.lean,
17.2 model and true marked cycle arcs. Degree-independent analytic model with existing general-degree Cyc. -/
module
public import GeneralMultibrot.UnboundedFirstVariation

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

namespace GeneralMultibrot.UnboundedNearRoot
open Function ElementarySchottkyConsequences
open UnboundedCuspTheory (CuspDegree)
variable [Deg : CuspDegree]

/-! ## The model of the collar

`X₀ (χ + iλ) = x_λ(χ)`, the uncorrected arcs of Section 17.2: a conformal map of the upper half-plane onto `{|E| > 1}` that
commutes with the translations by `2π` and `1`. The level is the imaginary part of the parameter. -/

/-- `x_λ(χ) = (i/2π) log (1 + e^{λ - iχ})` at `ω = χ + iλ`, with the branch of the paper (`log (1 + e^{-iω}) = -iω + Log (1 + e^{iω})`). -/
noncomputable def X₀ (ω : ℂ) : ℂ := ω / (2 * π) + I / (2 * π) * log (1 + exp (I * ω))

/-- `1 / X₀'` -/
noncomputable def D₀ (ω : ℂ) : ℂ := 2 * π * (1 + exp (I * ω))

/-- the inverse of `X₀`; its imaginary part is `log |E|` -/
noncomputable def Ω₀ (x : ℂ) : ℂ := 2 * π * x + I * log (1 - exp (2 * π * I * x))

lemma two_pi_ne : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)

lemma norm_q (ω : ℂ) : ‖exp (I * ω)‖ = Real.exp (-ω.im) := by rw [norm_exp]; simp

lemma norm_q_lt {ω : ℂ} (h : 0 < ω.im) : ‖exp (I * ω)‖ < 1 := by
  rw [norm_q, Real.exp_lt_one_iff]; linarith

lemma one_add_q_slit {ω : ℂ} (h : 0 < ω.im) : 1 + exp (I * ω) ∈ slitPlane := mem_slitPlane_of_norm_lt_one (norm_q_lt h)

lemma one_add_q_ne {ω : ℂ} (h : 0 < ω.im) : 1 + exp (I * ω) ≠ 0 := slitPlane_ne_zero (one_add_q_slit h)

lemma D₀_ne {ω : ℂ} (h : 0 < ω.im) : D₀ ω ≠ 0 := mul_ne_zero two_pi_ne (one_add_q_ne h)

lemma hasDerivAt_X₀ {ω : ℂ} (h : 0 < ω.im) : HasDerivAt X₀ (1 / D₀ ω) ω := by
  have h1 : HasDerivAt (fun ω : ℂ => 1 + exp (I * ω)) (exp (I * ω) * I) ω := by
    have : HasDerivAt (fun ω : ℂ => I * ω) I ω := by simpa using (hasDerivAt_id' ω).const_mul I
    exact this.cexp.const_add 1
  have h2 := ((hasDerivAt_id' ω).div_const (2 * π : ℂ)).add ((h1.clog (one_add_q_slit h)).const_mul (I / (2 * π)))
  refine h2.congr_deriv ?_
  have h3 := one_add_q_ne h
  have h4 := two_pi_ne
  rw [D₀]; field_simp
  linear_combination exp (I * ω) * I_sq

lemma exp_I_add (ω : ℂ) (m : ℤ) : exp (I * (ω + 2 * π * m)) = exp (I * ω) := by
  rw [mul_add, exp_add, show I * (2 * π * m) = m * (2 * π * I) by ring, exp_int_mul_two_pi_mul_I, mul_one]

lemma X₀_add (ω : ℂ) (m : ℤ) : X₀ (ω + 2 * π * m) = X₀ ω + m := by
  have := two_pi_ne
  rw [X₀, X₀, exp_I_add]; field_simp; ring

/-- `e^{2πi X₀} = e^{iω}/(1 + e^{iω})`; this is `E(x_λ(χ)) = -R e^{-iχ}` -/
lemma exp_X₀ {ω : ℂ} (h : 0 < ω.im) : exp (2 * π * I * X₀ ω) = exp (I * ω) / (1 + exp (I * ω)) := by
  have h1 : 2 * π * I * X₀ ω = I * ω - log (1 + exp (I * ω)) := by
    have := two_pi_ne
    rw [X₀]; field_simp; linear_combination log (1 + exp (I * ω)) * I_sq
  rw [h1, exp_sub, exp_log (one_add_q_ne h)]

lemma one_sub_exp_X₀ {ω : ℂ} (h : 0 < ω.im) : 1 - exp (2 * π * I * X₀ ω) = (1 + exp (I * ω))⁻¹ := by
  rw [exp_X₀ h]; have := one_add_q_ne h; field_simp; ring

/-- the field `V` along the arcs -/
lemma Vinf_X₀ {ω : ℂ} (h : 0 < ω.im) : Vinf (X₀ ω) * D₀ ω = I := by
  have h1 := one_sub_exp_X₀ h
  have h2 := one_add_q_ne h
  have h3 := two_pi_ne
  rw [Vinf, D₀, show exp (2 * π * I * X₀ ω) - 1 = -(1 + exp (I * ω))⁻¹ by rw [← h1]; ring]
  field_simp; linear_combination -I_sq

lemma Ω₀_X₀ {ω : ℂ} (h : 0 < ω.im) : Ω₀ (X₀ ω) = ω := by
  have h3 := two_pi_ne
  rw [Ω₀, one_sub_exp_X₀ h, log_inv _ (slitPlane_arg_ne_pi (one_add_q_slit h)), X₀]
  field_simp; ring

/-- the domain `{|E| > 1}` -/
def Dom : Set ℂ := {x | (exp (2 * π * I * x)).re < 1 / 2}

lemma re_q_lt {ω : ℂ} {a : ℝ} (ha : 0 < a) (h : a ≤ ω.im) :
    (exp (2 * π * I * X₀ ω)).re ≤ 1 / 2 - (1 - Real.exp (-a)) / 8 := by
  have hω : 0 < ω.im := ha.trans_le h
  rw [exp_X₀ hω]
  set q := exp (I * ω)
  have hq : ‖q‖ ≤ Real.exp (-a) := by simp only [q]; rw [norm_q]; exact Real.exp_le_exp.2 (by linarith)
  have hq1 : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hN : 0 < normSq (1 + q) := normSq_pos.2 (one_add_q_ne hω)
  have e : (q / (1 + q)).re = 1 / 2 - (1 - normSq q) / (2 * normSq (1 + q)) := by
    rw [div_re, ← add_div, eq_sub_iff_add_eq, div_add_div _ _ hN.ne' (by positivity), div_eq_iff (by positivity)]
    simp only [normSq_apply, add_re, add_im, one_re, one_im]; ring
  have h1 : normSq (1 + q) ≤ 4 := by
    rw [normSq_eq_norm_sq]
    have := norm_add_le (1 : ℂ) q
    rw [norm_one] at this
    nlinarith [norm_nonneg (1 + q)]
  have h2 : normSq q ≤ Real.exp (-a) := by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg q]
  rw [e]
  have : (1 - Real.exp (-a)) / 8 ≤ (1 - normSq q) / (2 * normSq (1 + q)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith

lemma hasDerivAt_Ω₀ {x : ℂ} (h : x ∈ Dom) :
    HasDerivAt Ω₀ (2 * π / (1 - exp (2 * π * I * x))) x ∧ ‖2 * π / (1 - exp (2 * π * I * x))‖ ≤ 4 * π := by
  have hre : 1 / 2 < (1 - exp (2 * π * I * x)).re := by
    have : (exp (2 * π * I * x)).re < 1 / 2 := h
    rw [sub_re, one_re]; linarith
  have hsl : 1 - exp (2 * π * I * x) ∈ slitPlane := Or.inl (by linarith)
  constructor
  · have h1 : HasDerivAt (fun x : ℂ => 2 * π * I * x) (2 * π * I) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * π * I : ℂ)
    have h0 : HasDerivAt (fun x : ℂ => 2 * π * x) (2 * π) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * π : ℂ)
    have h2 := h0.add (((h1.cexp.const_sub 1).clog hsl).const_mul I)
    refine h2.congr_deriv ?_
    have := slitPlane_ne_zero hsl
    field_simp; linear_combination -exp (2 * π * I * x) * I_sq
  · have h3 : 1 / 2 ≤ ‖1 - exp (2 * π * I * x)‖ := hre.le.trans (re_le_norm _)
    rw [norm_div, div_le_iff₀ (by linarith)]
    have : ‖(2 * π : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [this]; nlinarith [Real.pi_pos]

lemma margin {a : ℝ} (ha : 0 < a) : ∃ d > 0, ∀ ω : ℂ, a ≤ ω.im → ball (X₀ ω) d ⊆ Dom := by
  have hq1 : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hq0 := Real.exp_pos (-a)
  set κ := 1 - Real.exp (-a)
  have hκ : 0 < κ := by simp only [κ]; linarith
  have hc : Tendsto (fun u : ℂ => exp (2 * π * I * u) - 1) (𝓝 0) (𝓝 0) := by
    have : Continuous fun u : ℂ => exp (2 * π * I * u) - 1 := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨d, hd, hd'⟩ := Metric.tendsto_nhds_nhds.1 hc (κ ^ 2 / 8) (by positivity)
  refine ⟨d, hd, fun ω hω x hx => ?_⟩
  have hω0 : 0 < ω.im := ha.trans_le hω
  have h1 := re_q_lt ha hω
  have h2 := hd' (x := x - X₀ ω) (by rw [dist_zero_right]; exact mem_ball_iff_norm.1 hx)
  rw [dist_zero_right] at h2
  have h3 : ‖exp (2 * π * I * X₀ ω)‖ ≤ 1 / κ := by
    rw [exp_X₀ hω0, norm_div]
    have h4 : ‖exp (I * ω)‖ ≤ Real.exp (-a) := by rw [norm_q]; exact Real.exp_le_exp.2 (by linarith)
    have h5 : κ ≤ ‖1 + exp (I * ω)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-exp (I * ω))
      rw [norm_one, norm_neg, sub_neg_eq_add] at this; simp only [κ]; linarith
    gcongr; linarith
  have h6 : exp (2 * π * I * x) = exp (2 * π * I * X₀ ω) + exp (2 * π * I * X₀ ω) * (exp (2 * π * I * (x - X₀ ω)) - 1) := by
    rw [mul_sub_one, ← exp_add]; ring_nf
  have h7 : ‖exp (2 * π * I * X₀ ω) * (exp (2 * π * I * (x - X₀ ω)) - 1)‖ < κ / 8 := by
    rw [norm_mul]
    calc _ ≤ 1 / κ * ‖exp (2 * π * I * (x - X₀ ω)) - 1‖ := by gcongr
      _ < 1 / κ * (κ ^ 2 / 8) := by gcongr
      _ = κ / 8 := by field_simp
  rw [Dom, mem_ofPred_eq, h6, add_re]
  linarith [re_le_norm (exp (2 * π * I * X₀ ω) * (exp (2 * π * I * (x - X₀ ω)) - 1))]

/-- `X₀` is bi-Lipschitz on bounded parts of the collar: the lower bound -/
lemma X₀_lower {a B : ℝ} (ha : 0 < a) (hB : 0 < B) : ∃ c > 0, ∀ ω ω' : ℂ, a ≤ ω.im → a ≤ ω'.im → ‖ω - ω'‖ ≤ B →
    c * ‖ω - ω'‖ ≤ ‖X₀ ω - X₀ ω'‖ := by
  obtain ⟨d, hd, H⟩ := margin ha
  refine ⟨min (1 / (4 * π)) (d / B), by positivity, fun ω ω' h1 h2 h3 => ?_⟩
  rcases lt_or_ge ‖X₀ ω - X₀ ω'‖ d with h | h
  · have h4 := (convex_ball (X₀ ω') d).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Ω₀)
      (f' := fun x => 2 * π / (1 - exp (2 * π * I * x))) (C := 4 * π)
      (fun x hx => (hasDerivAt_Ω₀ (H ω' h2 hx)).1.hasDerivWithinAt) (fun x hx => (hasDerivAt_Ω₀ (H ω' h2 hx)).2)
      (mem_ball_self hd) (mem_ball_iff_norm.2 h)
    rw [Ω₀_X₀ (ha.trans_le h1), Ω₀_X₀ (ha.trans_le h2)] at h4
    calc _ ≤ 1 / (4 * π) * ‖ω - ω'‖ := by gcongr; exact min_le_left _ _
      _ ≤ 1 / (4 * π) * (4 * π * ‖X₀ ω - X₀ ω'‖) := by gcongr
      _ = _ := by field_simp
  · calc _ ≤ d / B * B := by gcongr; exact min_le_right _ _
      _ = d := by field_simp
      _ ≤ _ := h

lemma norm_inv_D₀ {a : ℝ} (ha : 0 < a) {ω : ℂ} (h : a ≤ ω.im) : ‖1 / D₀ ω‖ ≤ 1 / (1 - Real.exp (-a)) := by
  have hq1 : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h4 : ‖exp (I * ω)‖ ≤ Real.exp (-a) := by rw [norm_q]; exact Real.exp_le_exp.2 (by linarith)
  have h5 := norm_sub_norm_le (1 : ℂ) (-exp (I * ω))
  rw [norm_one, norm_neg, sub_neg_eq_add] at h5
  rw [norm_div, norm_one, D₀, norm_mul]
  have : ‖(2 * π : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [this]
  have h6 : (1 - Real.exp (-a)) ≤ 2 * π * ‖1 + exp (I * ω)‖ := by nlinarith [Real.pi_gt_three]
  exact one_div_le_one_div_of_le (by linarith) h6

lemma X₀_lip {a : ℝ} (ha : 0 < a) {ω ω' : ℂ} (h : a ≤ ω.im) (h' : a ≤ ω'.im) :
    ‖X₀ ω - X₀ ω'‖ ≤ 1 / (1 - Real.exp (-a)) * ‖ω - ω'‖ :=
  (convex_halfSpace_im_ge a).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun ω => 1 / D₀ ω)
    (fun _ hx => (hasDerivAt_X₀ (ha.trans_le hx)).hasDerivWithinAt) (fun _ hx => norm_inv_D₀ ha hx) h' h

/-- the derivative of `X₀` is uniformly continuous -/
lemma X₀_approx {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∃ ρ > 0, ∀ ω ω₁ ω₂ : ℂ, a ≤ ω.im → ‖ω₁ - ω‖ ≤ ρ → ‖ω₂ - ω‖ ≤ ρ →
    ‖X₀ ω₁ - X₀ ω₂ - 1 / D₀ ω * (ω₁ - ω₂)‖ ≤ ε * ‖ω₁ - ω₂‖ := by
  have ha2 : 0 < a / 2 := by positivity
  have hq1 : Real.exp (-(a / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  set κ := 1 / (1 - Real.exp (-(a / 2)))
  have hκ : 0 < κ := by simp only [κ]; exact one_div_pos.2 (by linarith)
  have hc : Tendsto (fun u : ℂ => 2 * π * (exp (I * u) - 1)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun u : ℂ => 2 * π * (exp (I * u) - 1) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨ρ, hρ, H⟩ := Metric.tendsto_nhds_nhds.1 hc (ε / κ ^ 2) (by positivity)
  refine ⟨min (ρ / 2) (a / 2), by positivity, fun ω ω₁ ω₂ h h1 h2 => ?_⟩
  have him : ∀ x ∈ closedBall ω (min (ρ / 2) (a / 2)), a / 2 ≤ x.im := fun x hx => by
    rw [mem_closedBall_iff_norm] at hx
    have h3 := (abs_le.1 ((abs_im_le_norm (x - ω)).trans (hx.trans (min_le_right _ _)))).1
    rw [sub_im] at h3; linarith
  have hd : ∀ x ∈ closedBall ω (min (ρ / 2) (a / 2)), HasDerivWithinAt (fun x => X₀ x - 1 / D₀ ω * x) (1 / D₀ x - 1 / D₀ ω)
      (closedBall ω (min (ρ / 2) (a / 2))) x := fun x hx => by
    have := (hasDerivAt_X₀ (ha2.trans_le (him x hx))).sub ((hasDerivAt_id' x).const_mul (1 / D₀ ω))
    rw [mul_one] at this; exact this.hasDerivWithinAt
  have hb : ∀ x ∈ closedBall ω (min (ρ / 2) (a / 2)), ‖1 / D₀ x - 1 / D₀ ω‖ ≤ ε := fun x hx => by
    have h3 := him x hx
    have hω : a / 2 ≤ ω.im := by linarith
    have h4 : 1 / D₀ x - 1 / D₀ ω = 1 / D₀ x * (1 / D₀ ω) * (-(exp (I * ω) * (2 * π * (exp (I * (x - ω)) - 1)))) := by
      have e : exp (I * x) = exp (I * ω) * exp (I * (x - ω)) := by rw [← exp_add]; ring_nf
      have n1 := D₀_ne (ha2.trans_le h3)
      have n2 := D₀_ne (ha2.trans_le hω)
      rw [div_sub_div _ _ n1 n2, one_div_mul_one_div, one_div_mul_eq_div]
      congr 1; rw [D₀, D₀, e]; ring
    have h5 := H (x := x - ω) (by
      rw [dist_zero_right]; rw [mem_closedBall_iff_norm] at hx
      linarith [hx.trans (min_le_left _ _)])
    rw [dist_zero_right] at h5
    rw [h4, norm_mul, norm_mul, norm_neg, norm_mul]
    have h6 := norm_inv_D₀ ha2 h3
    have h7 := norm_inv_D₀ ha2 hω
    have h8 := (norm_q_lt (ha2.trans_le hω)).le
    calc _ ≤ κ * κ * (1 * (ε / κ ^ 2)) := by gcongr
      _ = ε := by field_simp
  have := (convex_closedBall ω _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (mem_closedBall_iff_norm.2 (le_min (h2.trans (min_le_left _ _)) (h2.trans (min_le_right _ _))))
    (mem_closedBall_iff_norm.2 (le_min (h1.trans (min_le_left _ _)) (h1.trans (min_le_right _ _))))
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

lemma X₀_bound {a b B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) : ∃ K > 0, ∀ ω : ℂ, a ≤ ω.im → ω.im ≤ b → |ω.re| ≤ B → ‖X₀ ω‖ ≤ K := by
  have hq1 : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hκ : 0 < 1 / (1 - Real.exp (-a)) := one_div_pos.2 (by linarith)
  refine ⟨‖X₀ (a * I)‖ + 1 / (1 - Real.exp (-a)) * (B + |b - a|) + 1, by positivity, fun ω h1 h2 h3 => ?_⟩
  have h4 := X₀_lip ha h1 (ω' := a * I) (by simp)
  have h5 := norm_sub_norm_le (X₀ ω) (X₀ (a * I))
  have h6 : ‖ω - a * I‖ ≤ B + |b - a| := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero]
    have : |ω.im - a| ≤ |b - a| := by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    simpa using add_le_add h3 this
  have h7 : 1 / (1 - Real.exp (-a)) * ‖ω - a * I‖ ≤ 1 / (1 - Real.exp (-a)) * (B + |b - a|) := by gcongr
  linarith

/-- gluing Lipschitz bounds along vertical lines -/
lemma glue_lip {e : ℂ → ℂ} {a b ε u v w : ℝ}
    (h1 : ∀ ω ω' : ℂ, ω.re ∈ Icc u v → ω'.re ∈ Icc u v → ω.im ∈ Icc a b → ω'.im ∈ Icc a b → ‖e ω - e ω'‖ ≤ ε * ‖ω - ω'‖)
    (h2 : ∀ ω ω' : ℂ, ω.re ∈ Icc v w → ω'.re ∈ Icc v w → ω.im ∈ Icc a b → ω'.im ∈ Icc a b → ‖e ω - e ω'‖ ≤ ε * ‖ω - ω'‖) :
    ∀ ω ω' : ℂ, ω.re ∈ Icc u w → ω'.re ∈ Icc u w → ω.im ∈ Icc a b → ω'.im ∈ Icc a b → ‖e ω - e ω'‖ ≤ ε * ‖ω - ω'‖ := by
  have key : ∀ ω ω' : ℂ, ω.re ∈ Icc u v → ω'.re ∈ Icc v w → ω.im ∈ Icc a b → ω'.im ∈ Icc a b →
      ‖e ω - e ω'‖ ≤ ε * ‖ω - ω'‖ := by
    intro ω ω' hω hω' hi hi'
    rcases eq_or_lt_of_le (hω.2.trans hω'.1) with h | h
    · exact h2 ω ω' ⟨by linarith [hω'.1], by linarith [hω'.2]⟩ hω' hi hi'
    set t := (v - ω.re) / (ω'.re - ω.re)
    have hd : 0 < ω'.re - ω.re := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hω.2]) hd.le
    have ht1 : t ≤ 1 := by rw [div_le_one hd]; linarith [hω'.1]
    set p : ℂ := ω + t * (ω' - ω)
    have hpr : p.re = v := by
      simp only [p, t, add_re, re_ofReal_mul, sub_re]; field_simp; ring
    have hpi : p.im ∈ Icc a b := by
      have : p.im = (1 - t) * ω.im + t * ω'.im := by simp only [p, add_im, im_ofReal_mul, sub_im]; ring
      rw [this]
      constructor
      · nlinarith [hi.1, hi'.1]
      · nlinarith [hi.2, hi'.2]
    have e1 := h1 ω p hω ⟨by rw [hpr]; linarith [hω.1, hω.2], hpr.le⟩ hi hpi
    have e2 := h2 p ω' ⟨hpr.ge, by rw [hpr]; linarith [hω'.1, hω'.2]⟩ hω' hpi hi'
    have n1 : ‖ω - p‖ = t * ‖ω - ω'‖ := by
      rw [show ω - p = t * (ω - ω') by simp only [p]; ring, norm_mul, norm_real, Real.norm_of_nonneg ht0]
    have n2 : ‖p - ω'‖ = (1 - t) * ‖ω - ω'‖ := by
      rw [show p - ω' = ((1 - t : ℝ) : ℂ) * (ω - ω') by simp only [p]; push_cast; ring, norm_mul, norm_real,
        Real.norm_of_nonneg (by linarith)]
    have := norm_sub_le_norm_sub_add_norm_sub (e ω) (e p) (e ω')
    rw [n1] at e1; rw [n2] at e2; linarith
  intro ω ω' hω hω' hi hi'
  rcases le_total ω.re v with h | h <;> rcases le_total ω'.re v with h' | h'
  · exact h1 _ _ ⟨hω.1, h⟩ ⟨hω'.1, h'⟩ hi hi'
  · exact key _ _ ⟨hω.1, h⟩ ⟨h', hω'.2⟩ hi hi'
  · rw [norm_sub_rev, norm_sub_rev ω]; exact key _ _ ⟨hω'.1, h'⟩ ⟨h, hω.2⟩ hi' hi
  · exact h2 _ _ ⟨h, hω.2⟩ ⟨h', hω'.2⟩ hi hi'

lemma lip_strip {e : ℂ → ℂ} {a b ε : ℝ} (M : ℕ) (h : ∀ m : ℤ, -(M : ℤ) ≤ m → m < M → ∀ ω ω' : ℂ,
      ω.re ∈ Icc (2 * π * m) (2 * π * (m + 1)) → ω'.re ∈ Icc (2 * π * m) (2 * π * (m + 1)) →
      ω.im ∈ Icc a b → ω'.im ∈ Icc a b → ‖e ω - e ω'‖ ≤ ε * ‖ω - ω'‖) (hM : 0 < M) :
    ∀ ω ω' : ℂ, |ω.re| ≤ 2 * π * M → |ω'.re| ≤ 2 * π * M → ω.im ∈ Icc a b → ω'.im ∈ Icc a b →
      ‖e ω - e ω'‖ ≤ ε * ‖ω - ω'‖ := by
  have key : ∀ N : ℕ, N < 2 * M → ∀ ω ω' : ℂ, ω.re ∈ Icc (2 * π * (-(M : ℝ))) (2 * π * (-(M : ℝ) + (N + 1))) →
      ω'.re ∈ Icc (2 * π * (-(M : ℝ))) (2 * π * (-(M : ℝ) + (N + 1))) → ω.im ∈ Icc a b → ω'.im ∈ Icc a b →
      ‖e ω - e ω'‖ ≤ ε * ‖ω - ω'‖ := by
    intro N
    induction N with
    | zero =>
      intro _
      have := h (-(M : ℤ)) le_rfl (by omega)
      push_cast at this ⊢
      simpa only [zero_add] using this
    | succ N ih =>
      intro hN
      have h1 := h (-(M : ℤ) + (N + 1)) (by omega) (by omega)
      push_cast at h1 ⊢
      refine glue_lip (ih (by omega)) ?_
      rw [← add_assoc (-(M : ℝ)) ((N : ℝ) + 1) 1]; exact h1
  intro ω ω' h1 h2
  have h3 := key (2 * M - 1) (by omega)
  have e1 : -(M : ℝ) + (((2 * M - 1 : ℕ) : ℝ) + 1) = M := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1] at h3
  rw [abs_le] at h1 h2
  exact h3 ω ω' ⟨by linarith, h1.2⟩ ⟨by linarith, h2.2⟩

end GeneralMultibrot.UnboundedNearRoot

namespace GeneralMultibrot.UnboundedNearRoot
open Function ElementarySchottkyConsequences
open UnboundedCuspTheory (CuspDegree)
variable [Deg : CuspDegree]
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ}

/-! ## The arcs and their union -/

/-- the arc `γ_{i,λ}(χ)` of Section 17.2 at `ω = χ + iλ`, in the chart of the edge `(w_i, w_{i+h})` -/
noncomputable def arc (Z : Cyc C Λ) (i : ℤ) (s ω : ℂ) : ℂ :=
  X₀ ω + ((ω.re / (2 * π) : ℝ) : ℂ) * (Z.δ (i + Z.h) s / Z.δ i s - 1) * X₀ (ω.im * I)

/-- the arcs of the edges at one vertex, one after the other: for `2πm ≤ Re ω ≤ 2π(m+1)` this is the point
`γ_{i+mh,λ}(χ - 2πm)` in the chart of the edge `(w_{i+mh}, w_{i+(m+1)h})`. -/
noncomputable def par (Z : Cyc C Λ) (i : ℤ) (s ω : ℂ) : ℂ :=
  Z.w (i + ⌊ω.re / (2 * π)⌋ * Z.h) s + Z.δ (i + ⌊ω.re / (2 * π)⌋ * Z.h) s *
    Z.arc (i + ⌊ω.re / (2 * π)⌋ * Z.h) s (ω - 2 * π * ⌊ω.re / (2 * π)⌋)

/-- the same point in the chart at `w_i` -/
noncomputable def chart (Z : Cyc C Λ) (i : ℤ) (s z : ℂ) : ℂ := (z - Z.w i s) / Z.δ i s

lemma of_chart (hs : s.re < Λ) (i : ℤ) (z : ℂ) : Z.w i s + Z.δ i s * Z.chart i s z = z := by
  rw [chart, mul_div_cancel₀ _ (δ_ne hs i)]; ring

lemma chart_of (hs : s.re < Λ) (i : ℤ) (x : ℂ) : Z.chart i s (Z.w i s + Z.δ i s * x) = x := by
  rw [chart, add_sub_cancel_left, mul_div_cancel_left₀ _ (δ_ne hs i)]

lemma arc_right (i : ℤ) (s : ℂ) {ω : ℂ} (hω : ω.re = 0) :
    Z.arc i s (ω + 2 * π) = 1 + Z.δ (i + Z.h) s / Z.δ i s * X₀ ω := by
  have h1 := X₀_add ω 1
  rw [Int.cast_one, mul_one] at h1
  have e : ω = ω.im * I := by apply Complex.ext <;> simp [hω]
  have h2 : (ω + 2 * π).re = 2 * π := by simp [hω]
  have h3 : (ω + 2 * π).im = ω.im := by simp
  rw [arc, h1, h2, h3, ← e, div_self (by positivity)]; push_cast; ring

lemma arc_left (i : ℤ) (s : ℂ) {ω : ℂ} (hω : ω.re = 0) : Z.arc i s ω = X₀ ω := by
  rw [arc, hω]; simp

lemma par_piece (hs : s.re < Λ) (i m : ℤ) {ω : ℂ} (h1 : 2 * π * m ≤ ω.re) (h2 : ω.re ≤ 2 * π * (m + 1)) :
    Z.par i s ω = Z.w (i + m * Z.h) s + Z.δ (i + m * Z.h) s * Z.arc (i + m * Z.h) s (ω - 2 * π * m) := by
  have hpi : 0 < 2 * π := by positivity
  rcases h2.lt_or_eq with h | h
  · have : ⌊ω.re / (2 * π)⌋ = m := by
      rw [Int.floor_eq_iff, le_div_iff₀ hpi, div_lt_iff₀ hpi]; constructor <;> linarith
    rw [par, this]
  · have : ⌊ω.re / (2 * π)⌋ = m + 1 := by rw [h, mul_div_cancel_left₀ _ hpi.ne']; exact_mod_cast Int.floor_intCast (m + 1)
    have hre : (ω - 2 * π * (m + 1 : ℤ)).re = 0 := by simp [h]
    rw [par, this, arc_left _ _ hre, show ω - 2 * π * m = (ω - 2 * π * (m + 1 : ℤ)) + 2 * π by push_cast; ring,
      arc_right _ _ hre]
    have h0 := δ_ne (Z := Z) hs (i + m * Z.h)
    rw [show i + (m + 1) * (Z.h : ℤ) = i + m * Z.h + Z.h by ring]
    generalize X₀ (ω - 2 * π * (m + 1 : ℤ)) = X
    have e : Z.δ (i + m * Z.h) s = Z.w (i + m * Z.h + Z.h) s - Z.w (i + m * Z.h) s := rfl
    field_simp; linear_combination -e

lemma par_shift (i m : ℤ) (s ω : ℂ) : Z.par i s (ω + 2 * π * m) = Z.par (i + m * Z.h) s ω := by
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have : ⌊(ω + 2 * π * m).re / (2 * π)⌋ = ⌊ω.re / (2 * π)⌋ + m := by
    have : (ω + 2 * π * m).re = ω.re + 2 * π * m := by simp
    rw [this, add_div, mul_div_cancel_left₀ _ hpi, Int.floor_add_intCast]
  rw [par, par, this, show i + (⌊ω.re / (2 * π)⌋ + m) * (Z.h : ℤ) = i + m * Z.h + ⌊ω.re / (2 * π)⌋ * Z.h by ring]
  congr 3; push_cast; ring

lemma arc_congr {i j : ℤ} (h : (Z.n : ℤ) ∣ j - i) : Z.arc j = Z.arc i := by
  funext s ω; rw [arc, arc, δ_congr h, δ_congr (i := i + Z.h) (j := j + Z.h) (by simpa using h)]

lemma par_congr {i j : ℤ} (h : (Z.n : ℤ) ∣ j - i) : Z.par j = Z.par i := by
  funext s ω
  have h' : (Z.n : ℤ) ∣ (j + ⌊ω.re / (2 * π)⌋ * Z.h) - (i + ⌊ω.re / (2 * π)⌋ * Z.h) := by simpa using h
  rw [par, par, w_congr h', δ_congr h', arc_congr h']

/-- `δ_{i+mh}/δ_i → 1` for integers `m` -/
lemma ratio_int (hC : 0 < C) (hS : Schottky) (m : ℤ) : Tendsto (fun x : Cyc C Λ × ℂ × ℤ =>
    x.1.δ (x.2.2 + m * x.1.h) x.2.1 / x.1.δ x.2.2 x.2.1) (lim C Λ) (𝓝 1) := by
  have := (pos_tendsto (C := C) (Λ := Λ) hC hS (m + 1)).sub (pos_tendsto (C := C) (Λ := Λ) hC hS m)
  push_cast at this
  rw [add_sub_cancel_left] at this
  refine this.congr fun x => ?_
  rw [pos, pos, ← sub_div]; congr 1; simp only [δ]
  rw [show x.2.2 + (m + 1) * (x.1.h : ℤ) = x.2.2 + m * x.1.h + x.1.h by ring]; ring

/-- the correction of one arc, in explicit form -/
lemma corr_bound {a b : ℝ} (ha : 0 < a) : ∃ K > 0, ∀ (p ρ r : ℂ) (η : ℝ), η ≤ 1 → ‖p‖ ≤ η → ‖ρ - 1‖ ≤ η → ‖r - 1‖ ≤ η →
    ∀ e : ℂ → ℂ, (∀ ω, e ω = p + (ρ - 1) * X₀ ω + ρ * (((ω.re / (2 * π) : ℝ) : ℂ) * (r - 1) * X₀ (ω.im * I))) →
      (∀ ω, ω.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ‖e ω‖ ≤ K * η) ∧
      ∀ ω ω', ω.re ∈ Icc 0 (2 * π) → ω'.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ω'.im ∈ Icc a b →
        ‖e ω - e ω'‖ ≤ K * η * ‖ω - ω'‖ := by
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨K₀, hK₀, HK⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha hpi.le
  have hq1 : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  set L := 1 / (1 - Real.exp (-a))
  have hL : 0 < L := one_div_pos.2 (by linarith)
  refine ⟨1 + 3 * K₀ + 3 * L + 2 * K₀, by positivity, fun p ρ r η hη1 hp hρ hr e he => ?_⟩
  have hη : 0 ≤ η := (norm_nonneg _).trans hp
  have hρ2 : ‖ρ‖ ≤ 2 := by
    have := norm_add_le (ρ - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
  have hX : ∀ ω : ℂ, ω.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc a b → ‖X₀ ω‖ ≤ K₀ := fun ω h1 h2 =>
    HK ω h2.1 h2.2 (by rw [abs_of_nonneg h1.1]; exact h1.2)
  have hY : ∀ ω : ℂ, ω.im ∈ Icc a b → ‖X₀ (ω.im * I)‖ ≤ K₀ := fun ω h2 =>
    HK _ (by simpa using h2.1) (by simpa using h2.2) (by simpa using hpi.le)
  have ht : ∀ ω : ℂ, ω.re ∈ Icc 0 (2 * π) → ‖((ω.re / (2 * π) : ℝ) : ℂ)‖ ≤ 1 := fun ω h => by
    rw [norm_real, Real.norm_of_nonneg (div_nonneg h.1 hpi.le), div_le_one hpi]; exact h.2
  refine ⟨fun ω h1 h2 => ?_, fun ω ω' h1 h1' h2 h2' => ?_⟩
  · rw [he]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have e1 : ‖ρ - 1‖ * ‖X₀ ω‖ ≤ η * K₀ := by gcongr; exact hX _ h1 h2
    have e2 : ‖ρ‖ * (‖((ω.re / (2 * π) : ℝ) : ℂ)‖ * ‖r - 1‖ * ‖X₀ (ω.im * I)‖) ≤ 2 * (1 * η * K₀) := by
      gcongr
      · exact ht _ h1
      · exact hY _ h2
    nlinarith
  · have e0 : e ω - e ω' = (ρ - 1) * (X₀ ω - X₀ ω') + ρ * ((((ω.re - ω'.re) / (2 * π) : ℝ) : ℂ) * (r - 1) * X₀ (ω.im * I))
        + ρ * (((ω'.re / (2 * π) : ℝ) : ℂ) * (r - 1) * (X₀ (ω.im * I) - X₀ (ω'.im * I))) := by
      rw [he, he]; push_cast; ring
    rw [e0]
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul]
    have n1 : |ω.re - ω'.re| ≤ ‖ω - ω'‖ := by rw [← sub_re]; exact abs_re_le_norm _
    have n2 : |ω.im - ω'.im| ≤ ‖ω - ω'‖ := by rw [← sub_im]; exact abs_im_le_norm _
    have e1 : ‖ρ - 1‖ * ‖X₀ ω - X₀ ω'‖ ≤ η * (L * ‖ω - ω'‖) := by gcongr; exact X₀_lip ha h2.1 h2'.1
    have e2 : ‖ρ‖ * (‖(((ω.re - ω'.re) / (2 * π) : ℝ) : ℂ)‖ * ‖r - 1‖ * ‖X₀ (ω.im * I)‖) ≤ 2 * (‖ω - ω'‖ * η * K₀) := by
      gcongr
      · rw [norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
        nlinarith [Real.pi_gt_three, norm_nonneg (ω - ω')]
      · exact hY _ h2
    have e3 : ‖ρ‖ * (‖((ω'.re / (2 * π) : ℝ) : ℂ)‖ * ‖r - 1‖ * ‖X₀ (ω.im * I) - X₀ (ω'.im * I)‖) ≤ 2 * (1 * η * (L * ‖ω - ω'‖)) := by
      gcongr
      · exact ht _ h1'
      · refine (X₀_lip ha (by simpa using h2.1) (by simpa using h2'.1)).trans ?_
        rw [← sub_mul, norm_mul, norm_I, mul_one, ← ofReal_sub, norm_real]
        gcongr; exact n2
    have : 0 ≤ η * ‖ω - ω'‖ := by positivity
    nlinarith

/-- **Lemma 17.1(b)**, in the form used: the arcs of the edges at one vertex, in the chart of one of them, are within `ε` of
the uncorrected arcs, together with difference quotients in `χ` and `λ`. -/
theorem par_close (hC : 0 < C) (hS : Schottky) {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (M : ℕ) : ∀ᶠ x in lim C Λ,
    (∀ ω, |ω.re| ≤ 2 * π * M → ω.im ∈ Icc a b → ‖x.1.chart x.2.2 x.2.1 (x.1.par x.2.2 x.2.1 ω) - X₀ ω‖ ≤ ε) ∧
    ∀ ω ω', |ω.re| ≤ 2 * π * M → |ω'.re| ≤ 2 * π * M → ω.im ∈ Icc a b → ω'.im ∈ Icc a b →
      ‖(x.1.chart x.2.2 x.2.1 (x.1.par x.2.2 x.2.1 ω) - X₀ ω) - (x.1.chart x.2.2 x.2.1 (x.1.par x.2.2 x.2.1 ω') - X₀ ω')‖
        ≤ ε * ‖ω - ω'‖ := by
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨K, hK, HK⟩ := corr_bound (a := a) (b := b) ha
  set η := min 1 (ε / K)
  have hη : 0 < η := by positivity
  have hηε : K * η ≤ ε := by
    calc _ ≤ K * (ε / K) := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp
  have hev : ∀ᶠ x in lim C Λ, ∀ m ∈ Finset.Icc (-(M + 1 : ℤ)) (M + 1), ‖x.1.pos x.2.2 m x.2.1 - (m : ℂ)‖ ≤ η ∧
      ‖x.1.δ (x.2.2 + m * x.1.h) x.2.1 / x.1.δ x.2.2 x.2.1 - 1‖ ≤ η ∧
      ‖x.1.δ (x.2.2 + m * x.1.h + x.1.h) x.2.1 / x.1.δ (x.2.2 + m * x.1.h) x.2.1 - 1‖ ≤ η := by
    rw [Filter.eventually_all_finset]
    intro m _
    have h1 := Metric.tendsto_nhds.1 (pos_tendsto (C := C) (Λ := Λ) hC hS m) η hη
    have h2 := Metric.tendsto_nhds.1 (ratio_int (C := C) (Λ := Λ) hC hS m) η hη
    have h3 := Metric.tendsto_nhds.1 ((ratio_tendsto (C := C) (Λ := Λ) hC hS).comp (tendsto_shift fun Z => m * Z.h)) η hη
    filter_upwards [h1, h2, h3] with x h1 h2 h3
    rw [dist_eq_norm_sub] at h1 h2 h3
    exact ⟨h1.le, h2.le, h3.le⟩
  filter_upwards [hev, lim_s Λ] with x h1 hs
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 hs ⊢
  set e : ℂ → ℂ := fun ω => Z.chart i s (Z.par i s ω) - X₀ ω
  have hpiece : ∀ m : ℤ, -(M + 1 : ℤ) ≤ m → m ≤ M + 1 →
      (∀ ω : ℂ, ω.re ∈ Icc (2 * π * m) (2 * π * (m + 1)) → ω.im ∈ Icc a b → ‖e ω‖ ≤ K * η) ∧
      ∀ ω ω' : ℂ, ω.re ∈ Icc (2 * π * m) (2 * π * (m + 1)) → ω'.re ∈ Icc (2 * π * m) (2 * π * (m + 1)) →
        ω.im ∈ Icc a b → ω'.im ∈ Icc a b → ‖e ω - e ω'‖ ≤ K * η * ‖ω - ω'‖ := by
    intro m hm1 hm2
    obtain ⟨p1, p2, p3⟩ := h1 m (Finset.mem_Icc.2 ⟨hm1, hm2⟩)
    obtain ⟨H1, H2⟩ := HK _ _ _ η (min_le_left _ _) p1 p2 p3 _ (fun ω => rfl)
    have hre : ∀ ω : ℂ, ω.re ∈ Icc (2 * π * m) (2 * π * (m + 1)) → (ω - 2 * π * m).re ∈ Icc 0 (2 * π) := fun ω h => by
      have : (ω - 2 * π * m).re = ω.re - 2 * π * m := by simp
      rw [this]; constructor <;> linarith [h.1, h.2]
    have him : ∀ ω : ℂ, (ω - 2 * π * m).im = ω.im := fun ω => by simp
    have he : ∀ ω : ℂ, ω.re ∈ Icc (2 * π * m) (2 * π * (m + 1)) → e ω = (Z.pos i m s - m)
        + (Z.δ (i + m * Z.h) s / Z.δ i s - 1) * X₀ (ω - 2 * π * m) + Z.δ (i + m * Z.h) s / Z.δ i s *
          ((((ω - 2 * π * m).re / (2 * π) : ℝ) : ℂ) * (Z.δ (i + m * Z.h + Z.h) s / Z.δ (i + m * Z.h) s - 1)
            * X₀ ((ω - 2 * π * m).im * I)) := fun ω h => by
      have h0 := X₀_add (ω - 2 * π * m) m
      rw [sub_add_cancel] at h0
      simp only [e]
      rw [h0, par_piece hs i m h.1 h.2, chart, pos, arc, add_sub_right_comm, add_div, mul_div_right_comm]; ring
    refine ⟨fun ω h h' => ?_, fun ω ω' h h' hi hi' => ?_⟩
    · rw [he ω h]; exact H1 _ (hre _ h) (by rw [him]; exact h')
    · have := H2 _ _ (hre _ h) (hre _ h') (by rw [him]; exact hi) (by rw [him]; exact hi')
      rw [he ω h, he ω' h']
      rwa [sub_sub_sub_cancel_right] at this
  constructor
  · intro ω h1 h2
    have hfl := Int.floor_le (ω.re / (2 * π))
    have hfl2 := Int.lt_floor_add_one (ω.re / (2 * π))
    rw [le_div_iff₀ hpi] at hfl
    rw [div_lt_iff₀ hpi] at hfl2
    rw [abs_le] at h1
    have g1 : -(M + 1 : ℤ) ≤ ⌊ω.re / (2 * π)⌋ := by
      rw [Int.le_floor, le_div_iff₀ hpi]; push_cast; linarith [h1.1]
    have g2 : ⌊ω.re / (2 * π)⌋ ≤ M + 1 := by
      have : (⌊ω.re / (2 * π)⌋ : ℝ) ≤ M := by
        by_contra hc; push Not at hc
        nlinarith [h1.2]
      have : ⌊ω.re / (2 * π)⌋ ≤ M := by exact_mod_cast this
      omega
    exact ((hpiece _ g1 g2).1 ω ⟨by linarith, by linarith⟩ h2).trans hηε
  · intro ω ω' h1 h1' h2 h2'
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · have h3 := (hpiece 0 (by simp) (by simp)).2 ω ω'
      simp only [Nat.cast_zero, mul_zero, abs_nonpos_iff] at h1 h1'
      exact (h3 (by simp [h1, hpi.le]) (by simp [h1', hpi.le]) h2 h2').trans (by gcongr)
    · refine (lip_strip (e := e) (ε := K * η) M (fun m hm1 hm2 => (hpiece m (by omega) (by omega)).2) hM ω ω' h1 h1' h2 h2').trans ?_
      gcongr

lemma re_red (ω : ℂ) : ∃ (m : ℤ) (ω₁ : ℂ), ω = ω₁ + 2 * π * m ∧ ω₁.re ∈ Icc 0 (2 * π) ∧ ω₁.im = ω.im := by
  have hpi : 0 < 2 * π := by positivity
  have hfl := Int.floor_le (ω.re / (2 * π))
  have hfl2 := Int.lt_floor_add_one (ω.re / (2 * π))
  rw [le_div_iff₀ hpi] at hfl
  rw [div_lt_iff₀ hpi] at hfl2
  refine ⟨⌊ω.re / (2 * π)⌋, ω - 2 * π * ⌊ω.re / (2 * π)⌋, by ring, ?_, by simp⟩
  have : (ω - 2 * π * ⌊ω.re / (2 * π)⌋).re = ω.re - 2 * π * ⌊ω.re / (2 * π)⌋ := by simp
  rw [this]; constructor <;> linarith

lemma norm_D₀_le {ω : ℂ} (h : 0 < ω.im) : ‖D₀ ω‖ ≤ 4 * π := by
  rw [D₀, norm_mul]
  have : ‖(2 * π : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  have h2 := norm_add_le (1 : ℂ) (exp (I * ω))
  rw [norm_one] at h2
  rw [this]; nlinarith [norm_q_lt h, Real.pi_pos]


end Cyc
end GeneralMultibrot.UnboundedNearRoot
