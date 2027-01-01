/- Degree-neutral source by Kaarel Kurik, mandelbrot-mlc, Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; Passage.lean lines 2704-3190.
Explicit general family of analytic returns, not a quadratic identity. -/
module
public import GeneralMultibrot.PassageTransitions

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory Function
open scoped Real Interval
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false

namespace GeneralMultibrot.Passage
/-! ## The residue computation in the directed coordinate -/

lemma segInt_affine (φ : ℂ → ℂ) (w d x y : ℂ) :
    segInt φ (w + d * x) (w + d * y) = segInt (fun x => d * φ (w + d * x)) x y := by
  unfold segInt
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e : w + d * x + t * (w + d * y - (w + d * x)) = w + d * (x + t * (y - x)) := by ring
  simp only [e]; ring

/-- `log(x/i)`: a branch of the logarithm off the negative imaginary axis. -/
noncomputable def Lup (x : ℂ) : ℂ := Complex.log (-I * x)
/-- `log(ix)`: a branch of the logarithm off the positive imaginary axis. -/
noncomputable def Llo (x : ℂ) : ℂ := Complex.log (I * x)

lemma Lup_deriv {x : ℂ} (hx : 0 < x.im ∨ x.re ≠ 0) : HasDerivAt Lup x⁻¹ x := by
  have h1 : -I * x ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]; simpa using hx
  have h2 : HasDerivAt (fun x : ℂ => -I * x) (-I) x := by simpa using (hasDerivAt_id x).const_mul (-I)
  have h3 : x ≠ 0 := by rintro rfl; simp at hx
  refine (h2.clog h1).congr_deriv ?_
  field_simp

lemma Llo_deriv {x : ℂ} (hx : x.im < 0 ∨ x.re ≠ 0) : HasDerivAt Llo x⁻¹ x := by
  have h1 : I * x ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]; simpa using hx
  have h2 : HasDerivAt (fun x : ℂ => I * x) I x := by simpa using (hasDerivAt_id x).const_mul I
  have h3 : x ≠ 0 := by rintro rfl; simp at hx
  refine (h2.clog h1).congr_deriv ?_
  field_simp

/-- The two branches differ by `πi` on the left and by `-πi` on the right. -/
lemma Lup_sub_Llo {x : ℂ} :
    (0 < x.re → Lup x - Llo x = -(π * I)) ∧ (x.re < 0 → Lup x - Llo x = π * I) := by
  have e : -I * x = -(I * x) := by ring
  have him : (I * x).im = x.re := by simp
  constructor
  · intro h
    rw [Lup, Llo, e, Complex.log, Complex.log, norm_neg,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by rw [him]; exact h)]
    push_cast; ring
  · intro h
    rw [Lup, Llo, e, Complex.log, Complex.log, norm_neg,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg (by rw [him]; exact h)]
    push_cast; ring

/-- **The residue theorem of Step 1** of the proof of Proposition 16.9, for a closed polygon with vertices
`P_0, …, P_n` that goes once around `w_0`. "Once around" is expressed by the hypotheses: the sides
`[P_s, P_{s+1}]` avoid the negative imaginary axis of the directed coordinate, and the closing chord lies
in the lower half-plane and goes from left to right. -/
lemma residue {c : Comp} {s : ℂ} (hF : Differentiable ℂ (c.F (exp s)))
    (hfix : c.F (exp s) (c.w0 s) = c.w0 s) (hmult : deriv (c.F (exp s)) (c.w0 s) = exp (exp s))
    (hd : c.d0 s ≠ 0) (hμ : exp (exp s) - 1 ≠ 0) {U : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U)
    (h0U : (0 : ℂ) ∈ U) (hV : ∀ x ∈ U, x ≠ 0 → c.V0 s x ≠ 0) (x : ℕ → ℂ) (n : ℕ)
    (hside : ∀ k < n, ∃ T : Set ℂ, Convex ℝ T ∧ T ⊆ U ∧ (∀ y ∈ T, 0 < y.im ∨ y.re ≠ 0) ∧
      x k ∈ T ∧ x (k + 1) ∈ T)
    (h0 : x 0 ∈ U ∧ (x 0).im < 0 ∧ 0 < (x 0).re) (hn : x n ∈ U ∧ (x n).im < 0 ∧ (x n).re < 0) :
    ∑ k ∈ Finset.range n, segInt (om (c.F (exp s))) (c.w0 s + c.d0 s * x k)
        (c.w0 s + c.d0 s * x (k + 1))
      + segInt (om (c.F (exp s))) (c.w0 s + c.d0 s * x n) (c.w0 s + c.d0 s * x 0)
      = 2 * π * I * ((exp (exp s) + 1) / (2 * (exp (exp s) - 1))) := by
  set F := c.F (exp s) with hFdef
  set w := c.w0 s
  set d := c.d0 s
  set μ := exp (exp s) with hμdef
  set W : ℂ → ℂ := c.V0 s with hW
  have hWv : ∀ x, d * (μ - 1) * W x = F (w + d * x) - (w + d * x) := by
    intro x
    simp only [hW, Comp.V0]
    rw [mul_div_cancel₀]; exact mul_ne_zero hd hμ
  have hWd : ∀ x, HasDerivAt W ((deriv F (w + d * x) - 1) / (μ - 1)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℂ => w + d * x) d x := by
      simpa using ((hasDerivAt_id x).const_mul d).const_add w
    have h2 := (((hF _).hasDerivAt.comp x h1).sub h1).div_const (d * (μ - 1))
    refine h2.congr_deriv ?_
    field_simp
  have hWdiff : Differentiable ℂ W := fun x => (hWd x).differentiableAt
  have hW0 : W 0 = 0 := by
    have := hWv 0
    rw [mul_zero, add_zero, hfix, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hd hμ)
  have hW'0 : deriv W 0 = 1 := by
    rw [(hWd 0).deriv, mul_zero, add_zero, hmult, div_self hμ]
  set Q : ℂ → ℂ := dslope W 0 with hQ
  have hQmul : ∀ x, W x = x * Q x := by
    intro x
    have := sub_smul_dslope W 0 x
    simp only [sub_zero, hW0, smul_eq_mul] at this
    exact this.symm
  have hQd : DifferentiableOn ℂ Q U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0U)).2 hWdiff.differentiableOn
  have hQne : ∀ x ∈ U, Q x ≠ 0 := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [hQ, dslope_same, hW'0]; exact one_ne_zero
    · intro h; exact hV x hx hx0 (by rw [hQmul, h, mul_zero])
  -- the density in the directed coordinate is `N(x)/x`
  set N : ℂ → ℂ := fun x => (deriv F (w + d * x) + 1) / (2 * (μ - 1) * Q x) with hN
  have hdF : Differentiable ℂ (fun x => deriv F (w + d * x)) := by
    have h1 : Differentiable ℂ (deriv F) := fun z =>
      (hF.differentiableOn.deriv isOpen_univ).differentiableAt univ_mem
    exact h1.comp (by fun_prop)
  have hNd : DifferentiableOn ℂ N U :=
    ((hdF.add_const 1).differentiableOn).div (hQd.const_mul _)
      (fun x hx => mul_ne_zero (mul_ne_zero two_ne_zero hμ) (hQne x hx))
  have hN0 : N 0 = (μ + 1) / (2 * (μ - 1)) := by
    simp only [hN, mul_zero, add_zero, hmult, hQ, dslope_same, hW'0, mul_one]
  set R := (μ + 1) / (2 * (μ - 1)) with hR
  have hφ : ∀ x ∈ U, x ≠ 0 → d * om F (w + d * x) = dslope N 0 x + R * x⁻¹ := by
    intro x hx hx0
    have h1 : dslope N 0 x = x⁻¹ * (N x - R) := by
      rw [dslope_of_ne _ hx0, slope_def_field, hN0]; field_simp; ring
    have h2 := hQne x hx
    rw [h1, om, ← hWv, hQmul]
    simp only [hN]
    field_simp; ring
  obtain ⟨Φ, hΦ⟩ := exists_primitive hUc hU
    ((Complex.differentiableOn_dslope (hU.mem_nhds h0U)).2 hNd)
  -- integral along a segment in a convex set on which `L` is a logarithm
  have hseg : ∀ (L : ℂ → ℂ) (T : Set ℂ), Convex ℝ T → T ⊆ U →
      (∀ y ∈ T, y ≠ 0 ∧ HasDerivAt L y⁻¹ y) → ∀ a ∈ T, ∀ b ∈ T,
      segInt (om F) (w + d * a) (w + d * b) = (Φ b + R * L b) - (Φ a + R * L a) := by
    intro L T hT hTU hL a ha b hb
    rw [segInt_affine]
    refine segInt_eq (Φ := fun y => Φ y + R * L y) hT ?_ (fun y hy => ?_) ha hb
    · have h1 : ContinuousOn (fun y => dslope N 0 y + R * y⁻¹) T := by
        have h2 := ((Complex.differentiableOn_dslope (hU.mem_nhds h0U)).2 hNd).continuousOn.mono hTU
        exact h2.add (continuousOn_const.mul (continuousOn_inv₀.mono fun y hy => (hL y hy).1))
      exact h1.congr fun y hy => hφ y (hTU hy) (hL y hy).1
    · rw [hφ y (hTU hy) (hL y hy).1]
      exact (hΦ y (hTU hy)).add ((hL y hy).2.const_mul R)
  have hsum : ∀ k ≤ n, ∑ k ∈ Finset.range k, segInt (om F) (w + d * x k) (w + d * x (k + 1))
      = (Φ (x k) + R * Lup (x k)) - (Φ (x 0) + R * Lup (x 0)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨T, hT, hTU, hTup, ha, hb⟩ := hside k (by omega)
      rw [Finset.sum_range_succ, ih (by omega), hseg Lup T hT hTU (fun y hy =>
        ⟨by rintro rfl; have := hTup 0 hy; simp at this, Lup_deriv (hTup y hy)⟩) _ ha _ hb]
      ring
  have hchord := hseg Llo (U ∩ {y | y.im < 0})
    (hUc.inter ((convex_Iio (0 : ℝ)).linear_preimage Complex.imLm)) inter_subset_left
    (fun y hy => ⟨by rintro rfl; have := hy.2; simp at this, Llo_deriv (Or.inl hy.2)⟩)
    (x n) ⟨hn.1, hn.2.1⟩ (x 0) ⟨h0.1, h0.2.1⟩
  rw [hsum n le_rfl, hchord]
  have h1 := Lup_sub_Llo.1 h0.2.2
  have h2 := Lup_sub_Llo.2 hn.2.2
  linear_combination R * h2 - R * h1

/-- `2πi (μ + 1)/(2(μ - 1)) = 2πi/v + O(|v|)`, `μ = e^v`. -/
lemma res_asymp : ∀ v : ℂ, v ≠ 0 → ‖v‖ ≤ 1 / 4 →
    exp v - 1 ≠ 0 ∧ ‖2 * π * I * ((exp v + 1) / (2 * (exp v - 1))) - 2 * π * I / v‖ ≤ 20 * ‖v‖ := by
  intro v hv0 hv
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set ρ := exp v - 1 - v - v ^ 2 / 2 with hρ
  have h1 : ‖ρ‖ ≤ ‖v‖ ^ 3 := by
    have := Complex.exp_bound (x := v) (by linarith) (n := 3) (by norm_num)
    have e : exp v - ∑ m ∈ Finset.range 3, v ^ m / (m.factorial : ℂ) = ρ := by
      simp [Finset.sum_range_succ, hρ, Nat.factorial]; ring
    rw [e] at this
    refine this.trans ?_
    have : (((3 : ℕ).succ : ℝ) * (((3 : ℕ).factorial : ℝ) * (3 : ℕ))⁻¹) ≤ 1 := by
      norm_num [Nat.factorial]
    exact mul_le_of_le_one_right (by positivity) this
  have h2 : ‖v‖ / 2 ≤ ‖exp v - 1‖ := by
    have h3 := Complex.norm_exp_sub_one_sub_id_le (x := v) (by linarith)
    have h4 := norm_le_norm_add_norm_sub (exp v - 1) v
    nlinarith
  have h3 : exp v - 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨h3, ?_⟩
  have e : 2 * π * I * ((exp v + 1) / (2 * (exp v - 1))) - 2 * π * I / v
      = 2 * π * I * ((v ^ 3 / 2 + v * ρ - 2 * ρ) / (2 * v * (exp v - 1))) := by
    have h4 : v ^ 3 / 2 + v * ρ - 2 * ρ = v * (exp v + 1) - 2 * (exp v - 1) := by rw [hρ]; ring
    rw [h4]; field_simp
  rw [e, norm_mul, norm_tpi, norm_div, norm_mul, norm_mul]
  have h4 : ‖v ^ 3 / 2 + v * ρ - 2 * ρ‖ ≤ 11 / 4 * ‖v‖ ^ 3 := by
    calc _ ≤ ‖v ^ 3 / 2‖ + ‖v * ρ‖ + ‖2 * ρ‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ ‖v‖ ^ 3 / 2 + 1 / 4 * ‖v‖ ^ 3 + 2 * ‖v‖ ^ 3 := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · rw [norm_div, norm_pow]; norm_num
          · rw [norm_mul]; exact mul_le_mul hv h1 (norm_nonneg _) (by norm_num)
          · rw [norm_mul]; norm_num; exact h1
      _ = _ := by ring
  have h5 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h5]
  have h6 : ‖v ^ 3 / 2 + v * ρ - 2 * ρ‖ / (2 * ‖v‖ * ‖exp v - 1‖) ≤ 11 / 4 * ‖v‖ := by
    rw [div_le_iff₀ (by positivity)]
    refine h4.trans ?_
    have : 11 / 4 * ‖v‖ * (2 * ‖v‖ * ‖exp v - 1‖) ≥ 11 / 4 * ‖v‖ * (2 * ‖v‖ * (‖v‖ / 2)) := by
      gcongr
    refine le_trans (le_of_eq ?_) this
    ring
  calc _ ≤ 2 * π * (11 / 4 * ‖v‖) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ ≤ _ := by nlinarith [Real.pi_lt_d2]

/-! ## The curve `Γ` -/

/-- `X(2πiξ) = (1 - 2ξ)/4 + (i/2π) log(2 sin πξ)`. -/
noncomputable def gam (ξ : ℝ) : ℂ :=
  (((1 - 2 * ξ) / 4 : ℝ) : ℂ) + ((Real.log (2 * Real.sin (π * ξ)) / (2 * π) : ℝ) : ℂ) * I

lemma X_gam {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1) : X (Complex.log (2 * π * I * ξ)) = gam ξ := by
  have hlt : ∀ s : ℝ, 0 ≤ s → s < 1 → ‖(2 * π * I * s : ℂ)‖ < 2 * π := by
    intro s hs0 hs
    rw [norm_mul, norm_tpi, Complex.norm_real, Real.norm_of_nonneg hs0]
    nlinarith [Real.pi_pos]
  have hsin : ∀ s : ℝ, exp (2 * π * I * s) - 1 = 2 * I * Real.sin (π * s) * exp (π * I * s) := by
    intro s
    have e1 : (2 * π * I * s : ℂ) = (π * s) * I + (π * s) * I := by ring
    have e2 : (π * I * s : ℂ) = (π * s) * I := by ring
    rw [e1, e2, Complex.exp_add]
    push_cast
    rw [Complex.sin]
    have : exp (-(π * s : ℂ) * I) * exp ((π * s : ℂ) * I) = 1 := by rw [← Complex.exp_add]; simp
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring_nf)) (1 : ℂ) * this
  set p : ℝ → ℂ := fun s => hq (2 * π * I * s) * exp (-(π * I * s)) with hp
  have hpv : ∀ s : ℝ, s ≠ 0 → p s = ((Real.sin (π * s) / (π * s) : ℝ) : ℂ) := by
    intro s hs
    have h2 := hq_mul (2 * π * I * s)
    rw [hsin] at h2
    have h3 : exp (π * I * s) * exp (-(π * I * s)) = 1 := by rw [← Complex.exp_add]; simp
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [hp]
    push_cast
    rw [eq_div_iff (mul_ne_zero hpi hs')]
    have hI : (2 * I : ℂ) ≠ 0 := by simp
    apply mul_left_cancel₀ hI
    push_cast at h2
    linear_combination exp (-(π * I * s)) * h2 + 2 * I * Complex.sin (π * s) * h3
  have hpre : ∀ s : ℝ, p s = ((p s).re : ℂ) := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · simp [hp, hq_zero]
    · rw [hpv s hs, Complex.ofReal_re]
  have hppos : ∀ s : ℝ, 0 ≤ s → s < 1 → 0 < (p s).re := by
    intro s hs0 hs1
    rcases eq_or_lt_of_le hs0 with rfl | hs
    · simp [hp, hq_zero]
    · rw [hpv s hs.ne', Complex.ofReal_re]
      have := Real.sin_pos_of_pos_of_lt_pi (x := π * s) (by positivity) (by nlinarith [Real.pi_pos])
      positivity
  have hpc : Continuous p := by
    have := hq_diff.continuous
    simp only [hp]; fun_prop
  have key := const_of_exp (U := Ico (0 : ℝ) 1)
    (f := fun s : ℝ => ell (2 * π * I * s) - π * I * s - (Real.log (p s).re : ℂ)) isPreconnected_Ico
    ?_ ?_ (s := ξ) (t := 0) ⟨h0.le, h1⟩ ⟨le_rfl, one_pos⟩
  · have hp0 : p 0 = 1 := by simp [hp, hq_zero]
    simp only [Complex.ofReal_zero, mul_zero, ell_zero, hp0, Complex.one_re, Real.log_one,
      sub_zero] at key
    have hne : (2 * π * I * ξ : ℂ) ≠ 0 := mul_ne_zero tpi_ne (by exact_mod_cast h0.ne')
    have hsp := Real.sin_pos_of_pos_of_lt_pi (x := π * ξ) (by positivity) (by nlinarith [Real.pi_pos])
    have e1 : Complex.log (2 * π * I * ξ) = (Real.log (2 * π * ξ) : ℂ) + π / 2 * I := by
      have e2 : (2 * π * I * ξ : ℂ) = ((2 * π * ξ : ℝ) : ℂ) * I := by push_cast; ring
      rw [e2, Complex.log_ofReal_mul (by positivity) Complex.I_ne_zero, Complex.log_I]
    have e3 : Real.log (p ξ).re = Real.log (2 * Real.sin (π * ξ)) - Real.log (2 * π * ξ) := by
      rw [hpv ξ h0.ne', Complex.ofReal_re, ← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    unfold X gam
    rw [Complex.exp_log hne, e1]
    have e4 : ell (2 * π * I * ξ) = π * I * ξ + (Real.log (p ξ).re : ℂ) := by linear_combination key
    rw [e4, e3]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  · refine ContinuousOn.sub (ContinuousOn.sub ?_ (by fun_prop)) ?_
    · refine ell_diff.continuousOn.comp (by fun_prop) (fun s hs => ?_)
      rw [mem_ball_zero_iff]; exact hlt s hs.1 hs.2
    · refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log ?_ fun s hs =>
        (hppos s hs.1 hs.2).ne')
      exact (Complex.continuous_re.comp hpc).continuousOn
  · intro s hs
    rw [Complex.exp_sub, Complex.exp_sub, exp_ell (hlt s hs.1 hs.2), ← Complex.ofReal_exp,
      Real.exp_log (hppos s hs.1 hs.2), ← hpre]
    simp only [hp, Complex.exp_neg]
    have h2 := hq_ne (hlt s hs.1 hs.2)
    have h3 := Complex.exp_ne_zero (π * I * s)
    field_simp

lemma gam_contOn {ε : ℝ} (hε : 0 < ε) : ContinuousOn gam (Icc ε (1 - ε)) := by
  unfold gam
  refine ContinuousOn.add (by fun_prop) (ContinuousOn.mul ?_ continuousOn_const)
  refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div_const ?_ _)
  refine ContinuousOn.log (by fun_prop) fun s hs => ?_
  have := Real.sin_pos_of_pos_of_lt_pi (x := π * s) (mul_pos Real.pi_pos (hε.trans_le hs.1))
    (by nlinarith [Real.pi_pos, hs.2])
  positivity

lemma gam_re (ξ : ℝ) : (gam ξ).re = (1 - 2 * ξ) / 4 := by
  simp only [gam, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring
lemma gam_im (ξ : ℝ) : (gam ξ).im = Real.log (2 * Real.sin (π * ξ)) / (2 * π) := by
  simp only [gam, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring

/-- The curve avoids the negative imaginary axis. -/
lemma gam_up {ξ : ℝ} : 0 < (gam ξ).im ∨ (gam ξ).re ≠ 0 := by
  by_cases h : ξ = 1 / 2
  · left
    rw [gam_im, h]
    have : π * (1 / 2) = π / 2 := by ring
    rw [this, Real.sin_pi_div_two]
    have := Real.log_pos (x := 2 * 1) (by norm_num)
    exact div_pos this (by positivity)
  · right
    rw [gam_re]
    intro h2
    apply h; linarith

lemma gam_symm (ξ : ℝ) : gam (1 - ξ) = gam ξ + (-1 / 2 + ξ) := by
  have : Real.sin (π * (1 - ξ)) = Real.sin (π * ξ) := by
    rw [show π * (1 - ξ) = π - π * ξ by ring, Real.sin_pi_sub]
  unfold gam
  rw [this]; push_cast; ring

/-- Near the ends the curve is below the real axis. -/
lemma gam_low {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ ≤ 1 / 500) : (gam ξ).im < -(1 / 7) := by
  rw [gam_im, div_lt_iff₀ (by positivity)]
  have hs := Real.sin_pos_of_pos_of_lt_pi (x := π * ξ) (by positivity) (by nlinarith [Real.pi_pos])
  have h2 : 2 * Real.sin (π * ξ) < Real.exp (-1) := by
    have h3 := Real.sin_le (x := π * ξ) (by positivity)
    have h4 : (0.36 : ℝ) < Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
    nlinarith [Real.pi_lt_d2]
  have h3 := (Real.log_lt_iff_lt_exp (by positivity)).2 h2
  nlinarith [Real.pi_lt_d2]

lemma V_ne {x : ℂ} (hx : |x.re| < 1) (h0 : x ≠ 0) : V x ≠ 0 := by
  intro h
  rw [V, div_eq_zero_iff] at h
  have h1 := h.resolve_right tpi_ne
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 h1)
  have h2 : x = n := by
    have h3 : 2 * π * I * x = 2 * π * I * n := by rw [hn]; ring
    exact mul_left_cancel₀ tpi_ne h3
  rw [h2] at hx h0
  simp only [Complex.intCast_re] at hx
  have h3 : |n| < 1 := by exact_mod_cast hx
  exact h0 (by rw [Int.abs_lt_one_iff.1 h3]; simp)

lemma V_diff : Differentiable ℂ V := by unfold V; fun_prop

lemma V_zero : V 0 = 0 := by simp [V]

lemma V_deriv_zero : deriv V 0 = 1 := by
  have h : HasDerivAt V ((exp (2 * π * I * 0) * (2 * π * I * 1)) / (2 * π * I)) 0 :=
    ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * π * I : ℂ)).cexp).sub_const 1).div_const _
  rw [h.deriv]; field_simp [tpi_ne]; simp

/-- The region of the directed coordinate in which the middle of the passage takes place. -/
lemma geo {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ (U : Set ℂ) (A d m₁ : ℝ), IsOpen U ∧ Convex ℝ U ∧
    (0 : ℂ) ∈ U ∧ 0 < A ∧ U ⊆ ball 0 A ∧ 0 < d ∧ d ≤ 1 / 10000 ∧ 0 < m₁ ∧
    (∀ ξ ∈ Icc (ε / 2) (1 - ε / 2), ball (gam ξ) (2 * d) ⊆ U ∧
      ∀ y ∈ ball (gam ξ) (2 * d), 0 < y.im ∨ y.re ≠ 0) ∧
    ∀ x ∈ U, m₁ * ‖x‖ ≤ ‖V x‖ := by
  have hG : IsCompact (gam '' Icc (ε / 2) (1 - ε / 2)) :=
    isCompact_Icc.image_of_continuousOn (gam_contOn (by positivity))
  obtain ⟨M, hM⟩ := hG.isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM _ (mem_image_of_mem gam (x := 1 / 2) ⟨by linarith, by linarith⟩))
  set B := M + 1 with hB
  set U : Set ℂ := Ioo (-(3 / 4) : ℝ) (3 / 4) ×ℂ Ioo (-B) B with hU
  have hUo : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hUc : Convex ℝ U := ((convex_Ioo (-(3 / 4) : ℝ) (3 / 4)).linear_preimage Complex.reLm).inter
    ((convex_Ioo (-B) B).linear_preimage Complex.imLm)
  have hup : IsOpen {y : ℂ | 0 < y.im ∨ y.re ≠ 0} :=
    (isOpen_lt continuous_const continuous_im : IsOpen {y : ℂ | 0 < y.im}).union
      (isOpen_ne_fun continuous_re continuous_const : IsOpen {y : ℂ | y.re ≠ 0})
  have hsub : gam '' Icc (ε / 2) (1 - ε / 2) ⊆ U ∩ {y : ℂ | 0 < y.im ∨ y.re ≠ 0} := by
    rintro _ ⟨ξ, hξ, rfl⟩
    refine ⟨?_, gam_up⟩
    have h1 := (Complex.abs_im_le_norm _).trans (hM _ (mem_image_of_mem gam hξ))
    have h2 := abs_le.1 h1
    rw [hU, Complex.mem_reProdIm, gam_re]
    exact ⟨⟨by linarith [hξ.1, hξ.2], by linarith [hξ.1, hξ.2]⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨d₀, hd₀, hd₀'⟩ := hG.exists_thickening_subset_open (hUo.inter hup) hsub
  -- lower bound of `V(x)/x`
  set R : Set ℂ := Icc (-(3 / 4) : ℝ) (3 / 4) ×ℂ Icc (-B) B with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hQc : Continuous (dslope V 0) := by
    have : DifferentiableOn ℂ (dslope V 0) univ :=
      (Complex.differentiableOn_dslope univ_mem).2 V_diff.differentiableOn
    exact continuousOn_univ.1 this.continuousOn
  have h0R : (0 : ℂ) ∈ R := by
    rw [hR, Complex.mem_reProdIm]; simp; constructor <;> linarith
  obtain ⟨x₀, hx₀, hmin⟩ := hRc.exists_isMinOn ⟨0, h0R⟩ hQc.norm.continuousOn
  have hQne : dslope V 0 x₀ ≠ 0 := by
    rcases eq_or_ne x₀ 0 with h | h
    · rw [h, dslope_same, V_deriv_zero]; exact one_ne_zero
    · intro h1
      have h2 := sub_smul_dslope V 0 x₀
      rw [h1, V_zero, smul_zero, sub_zero] at h2
      have h3 := hx₀.1
      exact V_ne (abs_lt.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩) h h2.symm
  obtain ⟨A, hA⟩ := hRc.isBounded.subset_ball 0
  have hUR : U ⊆ R := fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  refine ⟨U, A, min (d₀ / 2) (1 / 10000), ‖dslope V 0 x₀‖, hUo, hUc, ?_, ?_, hUR.trans hA,
    by positivity, min_le_right _ _, norm_pos_iff.2 hQne, fun ξ hξ => ?_, fun x hx => ?_⟩
  · rw [hU, Complex.mem_reProdIm]; simp; linarith
  · have := hA h0R
    rw [mem_ball_zero_iff, norm_zero] at this
    exact this
  · have h1 : ball (gam ξ) (2 * min (d₀ / 2) (1 / 10000)) ⊆ U ∩ {y : ℂ | 0 < y.im ∨ y.re ≠ 0} := by
      refine fun y hy => hd₀' (mem_thickening_iff.2 ⟨gam ξ, mem_image_of_mem _ hξ, ?_⟩)
      rw [mem_ball] at hy
      linarith [min_le_left (d₀ / 2) (1 / 10000)]
    exact ⟨fun y hy => (h1 hy).1, fun y hy => (h1 hy).2⟩
  · have h2 := sub_smul_dslope V 0 x
    rw [V_zero, sub_zero, sub_zero, smul_eq_mul] at h2
    rw [← h2, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hmin (hUR hx)) (norm_nonneg _)

lemma log_cont {t : ℂ} {ξ : ℝ} (h1 : 1 + t ≠ 0) (h2 : 2 * π * I * ξ / (1 + t) ∈ slitPlane) :
    ContinuousAt (fun p : ℂ × ℝ => Complex.log (2 * π * I * p.2 / (1 + p.1))) (t, ξ) := by
  have c1 : Continuous (fun p : ℂ × ℝ => (2 * π * I * p.2 : ℂ)) := by fun_prop
  have c2 : Continuous (fun p : ℂ × ℝ => 1 + p.1) := by fun_prop
  have h1' : (fun p : ℂ × ℝ => 1 + p.1) (t, ξ) ≠ 0 := h1
  have c3 := ContinuousAt.div c1.continuousAt c2.continuousAt h1'
  exact ContinuousAt.clog c3 h2

lemma X_unif {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ cover ∧ ∃ δt : ℝ, 0 < δt ∧ ∀ t : ℂ, ‖t‖ < δt →
      ∀ ξ ∈ Icc (ε / 2) (1 - ε / 2), Complex.log (2 * π * I * ξ / (1 + t)) ∈ K ∧
        ‖X (Complex.log (2 * π * I * ξ / (1 + t))) - gam ξ‖ < δ := by
  set Y := Icc (ε / 2) (1 - ε / 2) with hY
  have hfac : ∀ t : ℂ, ‖t‖ ≤ ε / 4 → 1 - ε / 4 ≤ ‖1 + t‖ ∧ 0 < (1 + t).re := by
    intro t ht
    constructor
    · have := norm_sub_norm_le (1 : ℂ) (-t)
      rw [sub_neg_eq_add, norm_neg, norm_one] at this; linarith
    · have := (abs_le.1 ((Complex.abs_re_le_norm t).trans ht)).1
      simp; linarith
  have hslit : ∀ t : ℂ, ‖t‖ ≤ ε / 4 → ∀ ξ ∈ Y, 2 * π * I * ξ / (1 + t) ∈ slitPlane := by
    intro t ht ξ hξ
    have h1 := (hfac t ht).2
    have hξ0 : 0 < ξ := by have := hξ.1; linarith
    rw [Complex.mem_slitPlane_iff]
    right
    have e : 2 * π * I * ξ / (1 + t) = ((2 * π * ξ : ℝ) : ℂ) * (I * (1 + t)⁻¹) := by
      push_cast; rw [div_eq_mul_inv]; ring
    have h2 : 0 < ((1 + t)⁻¹).re := by
      rw [Complex.inv_re]
      exact div_pos h1 (Complex.normSq_pos.2 (by rintro h; rw [h] at h1; simp at h1))
    rw [e, Complex.im_ofReal_mul]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    positivity
  have hcov : ∀ t : ℂ, ‖t‖ ≤ ε / 4 → ∀ ξ ∈ Y, Complex.log (2 * π * I * ξ / (1 + t)) ∈ cover := by
    intro t ht ξ hξ
    have h1 := (hfac t ht).1
    have hξ0 : 0 < ξ := by have := hξ.1; linarith
    rw [cover, Set.mem_ofPred_eq, Complex.log_re]
    refine Real.log_lt_log (norm_pos_iff.2 (Complex.slitPlane_ne_zero (hslit t ht ξ hξ))) ?_
    rw [norm_div, norm_mul, norm_tpi, Complex.norm_real, Real.norm_of_nonneg hξ0.le,
      div_lt_iff₀ (by linarith)]
    have := hξ.2
    nlinarith [Real.pi_pos]
  have hca : ∀ t : ℂ, ‖t‖ ≤ ε / 4 → ∀ ξ ∈ Y, ContinuousAt
      (fun p : ℂ × ℝ => Complex.log (2 * π * I * p.2 / (1 + p.1))) (t, ξ) := by
    intro t ht ξ hξ
    have h1 : (1 + t) ≠ 0 := by
      intro h; have := (hfac t ht).2; rw [h] at this; simp at this
    exact log_cont h1 (hslit t ht ξ hξ)
  refine ⟨(fun p : ℂ × ℝ => Complex.log (2 * π * I * p.2 / (1 + p.1))) '' (closedBall 0 (ε / 4) ×ˢ Y),
    ?_, ?_, ?_⟩
  · refine ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn ?_
    rintro ⟨t, ξ⟩ ⟨ht, hξ⟩
    exact (hca t (by simpa using ht) ξ hξ).continuousWithinAt
  · rintro _ ⟨⟨t, ξ⟩, ⟨ht, hξ⟩, rfl⟩
    exact hcov t (by simpa using ht) ξ hξ
  · have h0 : ‖(0 : ℂ)‖ ≤ ε / 4 := by rw [norm_zero]; positivity
    obtain ⟨δ', hδ', h1⟩ := unif (K := Y) isCompact_Icc
      (f := fun p : ℂ × ℝ => X (Complex.log (2 * π * I * p.2 / (1 + p.1)))) (p₀ := 0) (fun ξ hξ =>
        ContinuousAt.comp (g := X) (X_contOn.continuousAt (isOpen_cover.mem_nhds (hcov 0 h0 ξ hξ)))
          (hca 0 h0 ξ hξ)) hδ
    refine ⟨min δ' (ε / 4), by positivity, fun t ht ξ hξ => ⟨⟨(t, ξ), ⟨?_, hξ⟩, rfl⟩, ?_⟩⟩
    · rw [mem_closedBall_zero_iff]; exact (ht.trans_le (min_le_right _ _)).le
    · have h2 := h1 t (by rw [dist_zero_right]; exact ht.trans_le (min_le_left _ _)) ξ hξ
      have hξ0 : 0 < ξ := by have := hξ.1; linarith
      have hξ1 : ξ < 1 := by have := hξ.2; linarith
      simp only [add_zero, div_one] at h2
      rwa [X_gam hξ0 hξ1] at h2

end GeneralMultibrot.Passage
