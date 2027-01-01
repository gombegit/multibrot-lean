/-
Private GeneralMultibrot research development.
Port of degree-neutral Kaarel Kurik MLC/Cusps.lean Parts K--R,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
License retained in ported/LICENSE-Kurik-Apache-2.0.
Hyperbolic density area and exact puncture charts are checked actual
imports; finite unseen puncture costs are not postulated.
-/
module
public import GeneralMultibrot.UnboundedPuncturedArea
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedCuspTheory
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal
open GeneralMultibrot.UnboundedPuncturedArea (lam_comp_le)
set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
section PartK

open Set Filter Topology Metric
open scoped Real ComplexConjugate

/-! ## 14. The one-point contribution `k` of Lemma 3.1 -/

/-- `exp k`, as a function of the pseudohyperbolic distance `δ = tanh (l / 2)`: the density of the disk minus a point
over that of the disk. With `y = -log δ` it is `sinh y / y`. -/
noncomputable def kk (δ : ℝ) : ℝ := (1 - δ ^ 2) / (2 * δ * -Real.log δ)

lemma kk_eq {δ : ℝ} (h0 : 0 < δ) : kk δ = Real.sinh (-Real.log δ) / -Real.log δ := by
  rw [kk, Real.sinh_eq, neg_neg, Real.exp_neg, Real.exp_log h0]
  rcases eq_or_ne (Real.log δ) 0 with h | h
  · simp [h]
  · field_simp

lemma neg_log_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 0 < -Real.log δ := neg_pos.2 (Real.log_neg h0 h1)

lemma one_le_kk {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 1 ≤ kk δ := by
  have h := neg_log_pos h0 h1
  rw [kk_eq h0, one_le_div h]; exact Real.self_le_sinh_iff.2 h.le

lemma convexOn_sinh : ConvexOn ℝ (Ici 0) Real.sinh := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn ?_
  rw [Real.deriv_sinh]
  intro x hx y hy hxy
  rw [interior_Ici] at hx hy
  exact Real.cosh_le_cosh.2 (by rwa [abs_of_pos hx, abs_of_pos hy])

lemma kk_anti {δ₁ δ₂ : ℝ} (h0 : 0 < δ₁) (h : δ₁ ≤ δ₂) (h1 : δ₂ < 1) : kk δ₂ ≤ kk δ₁ := by
  have h2 : 0 < δ₂ := h0.trans_le h
  have a := neg_log_pos h0 (h.trans_lt h1)
  have b := neg_log_pos h2 h1
  have c : -Real.log δ₂ ≤ -Real.log δ₁ := neg_le_neg (Real.log_le_log h0 h)
  rw [kk_eq h0, kk_eq h2]
  set y := -Real.log δ₁
  set x := -Real.log δ₂
  have h3 := convexOn_sinh.2 (mem_Ici.2 a.le) (mem_Ici.2 (le_refl (0 : ℝ))) (div_nonneg b.le a.le)
    (sub_nonneg.2 ((div_le_one a).2 c)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.sinh_zero] at h3
  rw [div_mul_cancel₀ _ a.ne'] at h3
  rw [div_le_div_iff₀ b a]
  calc _ ≤ x / y * Real.sinh y * y := by gcongr
    _ = _ := by field_simp

/-- `k ≤ y ^ 2` for `y = -log δ ≤ 1`. -/
lemma log_kk_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hy : -Real.log δ ≤ 1) : Real.log (kk δ) ≤ (-Real.log δ) ^ 2 := by
  have h := neg_log_pos h0 h1
  have hk := one_le_kk h0 h1
  refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
  rw [kk_eq h0] at hk ⊢
  set y := -Real.log δ
  have b1 := Real.exp_bound (x := y) (by rw [abs_of_pos h]; exact hy) (n := 3) (by norm_num)
  have b2 := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_pos h]; exact hy) (n := 3) (by norm_num)
  rw [abs_neg] at b2
  rw [abs_of_pos h] at b1 b2
  have c1 := (abs_le.1 b1).2
  have c2 := (abs_le.1 b2).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at c1 c2
  rw [Real.sinh_eq, sub_le_iff_le_add, div_le_iff₀ h]
  nlinarith [pow_pos h 3]

/-! ## 15. A four-point form of the Liouville equation -/

/-- The sum over the four points `± s`, `± i s`. -/
noncomputable def four {M : Type*} [Add M] (t : ℂ → M) (s : ℝ) : M := t s + t (-s) + t (Complex.I * s) + t (-(Complex.I * s))

lemma tendsto_rot (u : ℂ) : Tendsto (fun s : ℝ => u * (s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have : Continuous fun s : ℝ => u * (s : ℂ) := by fun_prop
  simpa using this.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)

/-- The sum over four points of an analytic function that vanishes at `0` is `o(s ^ 2)`. -/
lemma four_analytic {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0) :
    Tendsto (fun s : ℝ => four (fun z => (h z).re) s / s ^ 2) (𝓝[>] 0) (𝓝 0) := by
  set h₁ := dslope h 0
  set h₂ := dslope h₁ 0
  set h₃ := dslope h₂ 0 with hh₃
  have a1 : AnalyticAt ℂ h₁ 0 := hh.dslope 0
  have a2 : AnalyticAt ℂ h₂ 0 := a1.dslope 0
  have a3 : AnalyticAt ℂ h₃ 0 := a2.dslope 0
  have e1 : ∀ z, h z = z * h₁ z := fun z => by simpa [h0] using (sub_smul_dslope h 0 z).symm
  have e2 : ∀ z, h₁ z = h₁ 0 + z * h₂ z := fun z => by
    have := sub_smul_dslope h₁ 0 z; simp only [sub_zero, smul_eq_mul] at this; rw [this]; ring
  have e3 : ∀ z, h₂ z = h₂ 0 + z * h₃ z := fun z => by
    have := sub_smul_dslope h₂ 0 z; simp only [sub_zero, smul_eq_mul] at this; rw [this]; ring
  have e : ∀ z, h z = z * h₁ 0 + z ^ 2 * h₂ 0 + z ^ 3 * h₃ z := fun z => by rw [e1, e2, e3]; ring
  have hc : ∀ u : ℂ, Tendsto (fun s : ℝ => h₃ (u * s)) (𝓝[>] 0) (𝓝 (h₃ 0)) := fun u =>
    a3.continuousAt.tendsto.comp (tendsto_rot u)
  have key : ∀ᶠ s : ℝ in 𝓝[>] 0, (((s : ℂ) * (h₃ (1 * s) - h₃ (-1 * s) - Complex.I * h₃ (Complex.I * s)
      + Complex.I * h₃ (-Complex.I * s))).re) = four (fun z => (h z).re) s / s ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [eq_div_iff (by positivity)]
    simp only [four, ← Complex.add_re]
    rw [e s, e (-s), e (Complex.I * s), e (-(Complex.I * s)), mul_comm (Complex.re _), ← Complex.re_ofReal_mul]
    congr 1
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI]; ring
    push_cast
    simp only [one_mul, neg_mul, mul_pow, neg_pow (Complex.I * (s : ℂ)), hI, hI3]
    ring
  refine Tendsto.congr' key ?_
  have h4 : Tendsto (fun s : ℝ => (s : ℂ) * (h₃ (1 * s) - h₃ (-1 * s) - Complex.I * h₃ (Complex.I * s)
      + Complex.I * h₃ (-Complex.I * s))) (𝓝[>] 0) (𝓝 (0 * (h₃ 0 - h₃ 0 - Complex.I * h₃ 0 + Complex.I * h₃ 0))) := by
    refine Tendsto.mul (by simpa using tendsto_rot 1) ?_
    exact (((hc 1).sub (hc (-1))).sub ((hc Complex.I).const_mul _)).add ((hc (-Complex.I)).const_mul _)
  rw [zero_mul] at h4
  have h5 := (Complex.continuous_re.tendsto _).comp h4
  rw [Complex.zero_re] at h5; exact h5

/-- The four-point sum of the square of a real part. -/
lemma four_sq {k : ℂ → ℂ} (hk : AnalyticAt ℂ k 0) (h0 : k 0 = 0) :
    Tendsto (fun s : ℝ => four (fun z => (k z).re ^ 2) s / s ^ 2) (𝓝[>] 0) (𝓝 (2 * ‖deriv k 0‖ ^ 2)) := by
  set k₁ := dslope k 0 with hk₁
  have a1 : AnalyticAt ℂ k₁ 0 := hk.dslope 0
  have e1 : ∀ z, k z = z * k₁ z := fun z => by simpa [h0] using (sub_smul_dslope k 0 z).symm
  have k10 : k₁ 0 = deriv k 0 := dslope_same k 0
  have hc : ∀ u : ℂ, Tendsto (fun s : ℝ => (u * k₁ (u * s)).re ^ 2) (𝓝[>] 0) (𝓝 ((u * deriv k 0).re ^ 2)) := fun u => by
    have h1 : Tendsto (fun s : ℝ => u * k₁ (u * s)) (𝓝[>] 0) (𝓝 (u * deriv k 0)) := by
      rw [← k10]; exact (a1.continuousAt.tendsto.comp (tendsto_rot u)).const_mul u
    exact ((Complex.continuous_re.tendsto _).comp h1).pow 2
  have key : ∀ᶠ s : ℝ in 𝓝[>] 0, (1 * k₁ (1 * s)).re ^ 2 + (-1 * k₁ (-1 * s)).re ^ 2 +
      (Complex.I * k₁ (Complex.I * s)).re ^ 2 + (-Complex.I * k₁ (-Complex.I * s)).re ^ 2 =
      four (fun z => (k z).re ^ 2) s / s ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have h1 : ∀ u : ℂ, (k (u * s)).re ^ 2 = s ^ 2 * (u * k₁ (u * s)).re ^ 2 := fun u => by
      rw [e1, show u * (s : ℂ) * k₁ (u * s) = s * (u * k₁ (u * s)) by ring, Complex.re_ofReal_mul]; ring
    rw [eq_div_iff (by positivity)]
    have h2 := h1 1; have h3 := h1 (-1); have h4 := h1 Complex.I; have h5 := h1 (-Complex.I)
    simp only [four]
    rw [show k s = k (1 * s) by rw [one_mul], show k (-s) = k (-1 * s) by rw [neg_one_mul],
      show -(Complex.I * (s : ℂ)) = -Complex.I * s by rw [neg_mul], h2, h3, h4, h5]
    ring
  refine Tendsto.congr' key ?_
  have h6 := (((hc 1).add (hc (-1))).add (hc Complex.I)).add (hc (-Complex.I))
  convert h6 using 2
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp; ring

/-- The logarithm of the density `|g'| / Re g`, the pullback of the hyperbolic metric of the right half-plane. -/
noncomputable def ld (g : ℂ → ℂ) (z : ℂ) : ℝ := Real.log (‖deriv g z‖ / (g z).re)

/-- **Four-point Liouville equation**: for `t = log (|g'| / Re g)`, the four-point sum of `t - t 0` is
`exp (2 t 0) s ^ 2 + o(s ^ 2)`. This replaces `Δ t = exp (2 t)` in the proof of Lemma 3.1. -/
lemma four_ld {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hpos : 0 < (g 0).re) (hd : deriv g 0 ≠ 0) :
    Tendsto (fun s : ℝ => four (fun z => ld g z - ld g 0) s / s ^ 2) (𝓝[>] 0) (𝓝 (Real.exp (ld g 0) ^ 2)) := by
  set a := (g 0).re with ha
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  -- the harmonic part
  set h : ℂ → ℂ := fun z => Complex.log (deriv g z / deriv g 0) with hh
  have hha : AnalyticAt ℂ h 0 := (hg.deriv.div analyticAt_const hd).clog (by simp [hd])
  have hh0 : h 0 = 0 := by simp [hh]
  set k : ℂ → ℂ := fun z => (g z - g 0) / a with hk
  have hka : AnalyticAt ℂ k 0 := (hg.sub analyticAt_const).div analyticAt_const ha0
  have hk0 : k 0 = 0 := by simp [hk]
  have hkd : deriv k 0 = deriv g 0 / a := ((hg.differentiableAt.hasDerivAt.sub_const _).div_const _).deriv
  set x : ℂ → ℝ := fun z => (k z).re with hx
  have hxc : Tendsto x (𝓝 0) (𝓝 0) := by
    have := (Complex.continuous_re.continuousAt.comp hka.continuousAt).tendsto
    rw [Function.comp_apply, hk0, Complex.zero_re] at this; exact this
  have hg1 : ∀ z, (g z).re = a * (1 + x z) := fun z => by
    simp only [hx, hk]
    rw [Complex.div_ofReal_re, Complex.sub_re, ← ha]; field_simp; ring
  -- the remainder of `log (1 + x)`
  set R : ℂ → ℝ := fun z => Real.log (1 + x z) - x z + x z ^ 2 / 2 with hR
  have hRb : ∀ᶠ z in 𝓝 (0 : ℂ), |R z| ≤ 2 * |x z| * x z ^ 2 := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), |x z| < 1 / 2 := by
      have := hxc.abs; rw [abs_zero] at this; exact this.eventually_lt_const (by norm_num)
    filter_upwards [h1] with z hz
    have h2 := Real.abs_log_sub_add_sum_range_le (x := -x z) (by rw [abs_neg]; linarith) 2
    rw [abs_neg] at h2
    have h3 : (∑ i ∈ Finset.range 2, (-x z) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - -x z) = R z := by
      simp only [hR, Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; rw [sub_neg_eq_add]; ring
    rw [h3] at h2
    refine h2.trans ?_
    rw [div_le_iff₀ (by linarith), ← sq_abs (x z)]
    have aux : ∀ w : ℝ, 0 ≤ w → w < 1 / 2 → w ^ (2 + 1) ≤ 2 * w * w ^ 2 * (1 - w) := fun w h0 h1 => by
      have := mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h1.le)
      have e : 2 * w * w ^ 2 * (1 - w) - w ^ (2 + 1) = 2 * (w ^ 3 * (1 / 2 - w)) := by ring
      exact sub_nonneg.1 (e ▸ mul_nonneg two_pos.le this)
    exact aux _ (abs_nonneg _) hz
  have hlx : ∀ᶠ z in 𝓝 (0 : ℂ), ld g z - ld g 0 = (h z).re - x z + x z ^ 2 / 2 - R z := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), -1 < x z := hxc.eventually_const_lt (by norm_num)
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), deriv g z ≠ 0 := hg.deriv.continuousAt.eventually_ne hd
    filter_upwards [h1, h2] with z hz hz'
    have h3 : 0 < 1 + x z := by linarith
    rw [ld, ld, Real.log_div (norm_ne_zero_iff.2 hz') (by rw [hg1]; positivity),
      Real.log_div (norm_ne_zero_iff.2 hd) (by positivity), hg1, Real.log_mul hpos.ne' h3.ne']
    simp only [hh, hR, Complex.log_re, norm_div]
    rw [Real.log_div (norm_ne_zero_iff.2 hz') (norm_ne_zero_iff.2 hd)]
    ring
  have l1 := four_analytic hha hh0
  have l2 := four_analytic hka hk0
  have l3 := four_sq hka hk0
  have l4 : Tendsto (fun s : ℝ => four R s / s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hu : ∀ u : ℂ, ∀ᶠ s : ℝ in 𝓝[>] 0, |R (u * s)| ≤ 2 * |x (u * s)| * x (u * s) ^ 2 := fun u =>
      (tendsto_rot u).eventually hRb
    have hxu : ∀ u : ℂ, Tendsto (fun s : ℝ => |x (u * s)|) (𝓝[>] 0) (𝓝 0) := fun u => by
      have := (hxc.comp (tendsto_rot u)).abs; simpa using this
    set m : ℝ → ℝ := fun s => |x (1 * s)| + |x (-1 * s)| + |x (Complex.I * s)| + |x (-Complex.I * s)| with hm
    have hm0 : Tendsto m (𝓝[>] 0) (𝓝 0) := by
      have := (((hxu 1).add (hxu (-1))).add (hxu Complex.I)).add (hxu (-Complex.I))
      simp only [add_zero] at this; exact this
    refine squeeze_zero_norm' (a := fun s => 2 * m s * (four (fun z => (k z).re ^ 2) s / s ^ 2)) ?_
      (by simpa using (hm0.const_mul 2).mul l3)
    filter_upwards [hu 1, hu (-1), hu Complex.I, hu (-Complex.I), self_mem_nhdsWithin] with s h1 h2 h3 h4 (hs : 0 < s)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hs 2), ← mul_div_assoc]
    gcongr
    simp only [four]
    rw [show (s : ℂ) = 1 * s by rw [one_mul], show -(1 * (s : ℂ)) = -1 * s by ring,
      show Complex.I * (1 * (s : ℂ)) = Complex.I * s by rw [one_mul], show -(Complex.I * (s : ℂ)) = -Complex.I * s by ring]
    change |R (1 * s) + R (-1 * s) + R (Complex.I * s) + R (-Complex.I * s)| ≤ 2 * m s *
      (x (1 * s) ^ 2 + x (-1 * s) ^ 2 + x (Complex.I * s) ^ 2 + x (-Complex.I * s) ^ 2)
    have n1 := abs_nonneg (x (1 * s)); have n2 := abs_nonneg (x (-1 * s))
    have n3 := abs_nonneg (x (Complex.I * s)); have n4 := abs_nonneg (x (-Complex.I * s))
    have t1 : |R (1 * s)| ≤ 2 * m s * x (1 * s) ^ 2 := h1.trans (by gcongr; simp only [hm]; linarith)
    have t2 : |R (-1 * s)| ≤ 2 * m s * x (-1 * s) ^ 2 := h2.trans (by gcongr; simp only [hm]; linarith)
    have t3 : |R (Complex.I * s)| ≤ 2 * m s * x (Complex.I * s) ^ 2 := h3.trans (by gcongr; simp only [hm]; linarith)
    have t4 : |R (-Complex.I * s)| ≤ 2 * m s * x (-Complex.I * s) ^ 2 := h4.trans (by gcongr; simp only [hm]; linarith)
    have := abs_add_le (R (1 * s) + R (-1 * s) + R (Complex.I * s)) (R (-Complex.I * s))
    have := abs_add_le (R (1 * s) + R (-1 * s)) (R (Complex.I * s))
    have := abs_add_le (R (1 * s)) (R (-1 * s))
    linarith
  have hsum : ∀ᶠ s : ℝ in 𝓝[>] 0, four (fun z => (h z).re) s / s ^ 2 - four (fun z => (k z).re) s / s ^ 2 +
      1 / 2 * (four (fun z => (k z).re ^ 2) s / s ^ 2) - four R s / s ^ 2 =
      four (fun z => ld g z - ld g 0) s / s ^ 2 := by
    have hu : ∀ u : ℂ, ∀ᶠ s : ℝ in 𝓝[>] 0, ld g (u * s) - ld g 0 = (h (u * s)).re - x (u * s) + x (u * s) ^ 2 / 2 -
      R (u * s) := fun u => (tendsto_rot u).eventually hlx
    filter_upwards [hu 1, hu (-1), hu Complex.I, hu (-Complex.I)] with s h1 h2 h3 h4
    rw [one_mul] at h1; rw [neg_one_mul] at h2; rw [neg_mul] at h4
    simp only [four, h1, h2, h3, h4, hx]
    ring
  have l5 := ((l1.sub l2).add (l3.const_mul (1 / 2))).sub l4
  refine (Tendsto.congr' hsum l5).trans (le_of_eq ?_)
  congr 1
  have h5 : 0 < ‖deriv g 0‖ := norm_pos_iff.2 hd
  rw [ld, Real.exp_log (by positivity), hkd, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  ring

end PartK

section PartL

open Set Filter Topology Metric
open scoped Real ComplexConjugate

/-! ## 16. Comparison with the product of one-point contributions (maximum principle) -/

/-- Schwarz–Pick for `lam`, for maps between open sets. -/
lemma Univ.exists_section {X : Set ℂ} {P : ℂ → ℂ} (h : Univ X P) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (P a) ∧ g (P a) = a ∧ ∀ᶠ y in 𝓝 (P a), P (g y) = y := by
  have hs := (h.diff.analyticAt (isOpen_ball.mem_nhds ha)).hasStrictDerivAt
  have hd := h.deriv_ne a ha
  exact ⟨hs.localInverse P _ a hd, (h.diff.analyticAt (isOpen_ball.mem_nhds ha)).analyticAt_localInverse hd,
    (hs.hasStrictFDerivAt_equiv hd).eventually_left_inverse.self_of_nhds,
    (hs.hasStrictFDerivAt_equiv hd).eventually_right_inverse⟩

/-- The density is continuous and positive. -/
lemma Univ.lam_cont {X : Set ℂ} {P : ℂ → ℂ} (h : Univ X P) (hX : IsOpen X) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ContinuousAt (lam X) (P a) ∧ 0 < lam X (P a) := by
  have hform : ∀ b ∈ ball (0 : ℂ) 1, lam X (P b) = 2 / (1 - ‖b‖ ^ 2) / ‖deriv P b‖ := fun b hb => by
    rw [eq_div_iff (norm_ne_zero_iff.2 (h.deriv_ne b hb))]; exact h.lam_mul hX hb
  have ha' := mem_ball_zero_iff.1 ha
  have hpos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hd := h.deriv_ne a ha
  constructor
  · obtain ⟨g, hg, hga, hPg⟩ := h.exists_section ha
    have h1 : ∀ᶠ y in 𝓝 (P a), g y ∈ ball (0 : ℂ) 1 :=
      hg.continuousAt.eventually (by rw [hga]; exact isOpen_ball.mem_nhds ha)
    have h2 : ContinuousAt (fun b => 2 / (1 - ‖b‖ ^ 2) / ‖deriv P b‖) (g (P a)) := by
      rw [hga]
      have c1 : ContinuousAt (deriv P) a := ((h.diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds ha)).continuousAt
      have c2 : ContinuousAt (fun b : ℂ => 1 - ‖b‖ ^ 2) a := by fun_prop
      have c3 : ContinuousAt (fun b : ℂ => 2 / (1 - ‖b‖ ^ 2)) a := continuousAt_const.div c2 hpos.ne'
      exact c3.div c1.norm (norm_ne_zero_iff.2 hd)
    have h3 : ContinuousAt (fun y => 2 / (1 - ‖g y‖ ^ 2) / ‖deriv P (g y)‖) (P a) :=
      ContinuousAt.comp (g := fun b => 2 / (1 - ‖b‖ ^ 2) / ‖deriv P b‖) (f := g) h2 hg.continuousAt
    refine h3.congr ?_
    filter_upwards [h1, hPg] with y hy1 hy2
    rw [← hform _ hy1, hy2]
  · rw [hform a ha]
    have := norm_pos_iff.2 hd
    positivity

lemma one_sub_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖mob a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + conj a * z‖ ^ 2 := by
  have h := norm_pos_iff.2 (mob_den ha hz)
  rw [← mob_id, mob, norm_div, div_pow, sub_div, div_self (by positivity)]

lemma hasDerivAt_mob' {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mob a) (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + conj a * z) ^ 2) z := by
  have h := ((hasDerivAt_id' z).add_const a).fun_div (((hasDerivAt_id' z).const_mul (conj a)).const_add 1) (mob_den ha hz)
  refine h.congr_deriv ?_
  congr 1
  have := Complex.mul_conj' a
  push_cast
  linear_combination -this

/-- The logarithmic density of the disk, pulled back by `F`. -/
lemma ld_disk {F : ℂ → ℂ} {ζ : ℂ} (hF : DifferentiableAt ℂ F ζ) (h1 : ‖F ζ‖ < 1) :
    0 < ((1 + F ζ) / (1 - F ζ)).re ∧ ld (fun ζ => (1 + F ζ) / (1 - F ζ)) ζ = Real.log (‖deriv F ζ‖ * (2 / (1 - ‖F ζ‖ ^ 2))) ∧
      deriv (fun ζ => (1 + F ζ) / (1 - F ζ)) ζ = 2 * deriv F ζ / (1 - F ζ) ^ 2 := by
  have hne := one_sub_ne h1
  have h2 := (hF.hasDerivAt.const_add 1).fun_div (hF.hasDerivAt.const_sub 1) hne
  have h3 : deriv (fun ζ => (1 + F ζ) / (1 - F ζ)) ζ = 2 * deriv F ζ / (1 - F ζ) ^ 2 := by
    rw [h2.deriv]; congr 1; ring
  have h4 : ((1 + F ζ) / (1 - F ζ)).re = (1 - ‖F ζ‖ ^ 2) / ‖1 - F ζ‖ ^ 2 := by
    rw [Complex.div_re, ← add_div, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply (F ζ)]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have h5 := norm_pos_iff.2 hne
  have h6 : 0 < 1 - ‖F ζ‖ ^ 2 := by nlinarith [norm_nonneg (F ζ)]
  refine ⟨by rw [h4]; positivity, ?_, h3⟩
  rw [ld, h3, h4, norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
  congr 1; field_simp

/-- The logarithmic density of the punctured disk, pulled back by `y`. -/
lemma ld_punct {y : ℂ → ℂ} {ζ y₀ : ℂ} (hy : DifferentiableAt ℂ y ζ) (h0 : y ζ ≠ 0) (h1 : ‖y ζ‖ < 1) (hy₀ : y₀ ≠ 0)
    (hs : y ζ / y₀ ∈ Complex.slitPlane) :
    0 < (-Complex.log (y ζ / y₀) - Complex.log y₀).re ∧
      ld (fun ζ => -Complex.log (y ζ / y₀) - Complex.log y₀) ζ = Real.log (‖deriv y ζ‖ / (‖y ζ‖ * -Real.log ‖y ζ‖)) ∧
      deriv (fun ζ => -Complex.log (y ζ / y₀) - Complex.log y₀) ζ = -(deriv y ζ / y ζ) := by
  have h2 : (-Complex.log (y ζ / y₀) - Complex.log y₀).re = -Real.log ‖y ζ‖ := by
    rw [Complex.sub_re, Complex.neg_re, Complex.log_re, Complex.log_re, norm_div,
      Real.log_div (norm_ne_zero_iff.2 h0) (norm_ne_zero_iff.2 hy₀)]; ring
  have h3 : deriv (fun ζ => -Complex.log (y ζ / y₀) - Complex.log y₀) ζ = -(deriv y ζ / y ζ) := by
    rw [(((hy.hasDerivAt.div_const y₀).clog hs).fun_neg.sub_const _).deriv]; field_simp
  have h4 := neg_log_pos (norm_pos_iff.2 h0) h1
  refine ⟨by rw [h2]; exact h4, ?_, h3⟩
  rw [ld, h3, h2, norm_neg, norm_div, div_div]

lemma one_add_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ s, 1 ≤ x i) :
    1 + ∑ i ∈ s, (x i - 1) ≤ ∏ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have h2 := hx i (Finset.mem_insert_self i s)
    have h3 := Finset.sum_nonneg fun j hj => sub_nonneg.2 (hx j (Finset.mem_insert_of_mem hj))
    nlinarith

lemma pd_pos {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) (h : z ≠ w) : 0 < pd w z := by
  rw [pd_eq]
  refine norm_pos_iff.2 (div_ne_zero ?_ (mob_den (by simpa using hw) hz))
  rw [← sub_eq_add_neg]; exact sub_ne_zero.2 h

/-- The quotient of the pullback of `λ_Ω` by the comparison density. -/
noncomputable def quo (Ω : Set ℂ) (f₀ : ℂ → ℂ) (W : Finset ℂ) (z : ℂ) : ℝ :=
  lam Ω (f₀ z) * ‖deriv f₀ z‖ * ((1 - ‖z‖ ^ 2) / 2) / ∏ w ∈ W, kk (pd w z)

set_option maxHeartbeats 1000000 in
/-- The quotient has no interior maximum larger than `1`. -/
lemma quo_no_max {Ω : Set ℂ} (hΩ : IsOpen Ω) {f₀ f : ℂ → ℂ} (hf : Univ Ω f) {W : Finset ℂ} (hWb : ∀ w ∈ W, ‖w‖ < 1)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) (hzW : z₀ ∉ W) (hf₀ : AnalyticAt ℂ f₀ z₀) (hf₀d : deriv f₀ z₀ ≠ 0) (h0 : f 0 = f₀ z₀)
    (h1 : 1 < quo Ω f₀ W z₀) (hmax : ∀ᶠ z in 𝓝 z₀, quo Ω f₀ W z ≤ quo Ω f₀ W z₀) : False := by
  -- the local lift `F` of `f` through `f₀`
  have hs := hf₀.hasStrictDerivAt
  set g := hs.localInverse f₀ _ z₀ hf₀d
  have hg : AnalyticAt ℂ g (f₀ z₀) := hf₀.analyticAt_localInverse hf₀d
  have hg0 : g (f₀ z₀) = z₀ := (hs.hasStrictFDerivAt_equiv hf₀d).eventually_left_inverse.self_of_nhds
  have hgr : ∀ᶠ y in 𝓝 (f₀ z₀), f₀ (g y) = y := (hs.hasStrictFDerivAt_equiv hf₀d).eventually_right_inverse
  have hfa : AnalyticAt ℂ f 0 := hf.diff.analyticAt (ball_mem_nhds _ one_pos)
  set F : ℂ → ℂ := fun ζ => g (f ζ) with hF
  have hFa : AnalyticAt ℂ F 0 := AnalyticAt.comp (g := g) (by rw [h0]; exact hg) hfa
  have hF0 : F 0 = z₀ := by simp only [hF, h0, hg0]
  have hfF : ∀ᶠ ζ in 𝓝 (0 : ℂ), f₀ (F ζ) = f ζ := hfa.continuousAt.eventually (by rw [h0]; exact hgr)
  have hFc : Tendsto F (𝓝 0) (𝓝 z₀) := by have := hFa.continuousAt.tendsto; rwa [hF0] at this
  have hf₀e : ∀ᶠ ζ in 𝓝 (0 : ℂ), AnalyticAt ℂ f₀ (F ζ) := hFc.eventually hf₀.eventually_analyticAt
  have hFe : ∀ᶠ ζ in 𝓝 (0 : ℂ), AnalyticAt ℂ F ζ := hFa.eventually_analyticAt
  have hder : ∀ᶠ ζ in 𝓝 (0 : ℂ), deriv f ζ = deriv f₀ (F ζ) * deriv F ζ := by
    filter_upwards [hfF.eventually_nhds, hf₀e, hFe] with ζ h2 h3 h4
    have h5 := h3.differentiableAt.hasDerivAt.comp ζ h4.differentiableAt.hasDerivAt
    exact (h5.congr_of_eventuallyEq (h2.mono fun _ h => h.symm)).deriv
  have hball : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
  have hFb : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖F ζ‖ < 1 := hFc.norm.eventually_lt_const hz₀
  have hFW : ∀ᶠ ζ in 𝓝 (0 : ℂ), F ζ ∉ W := hFc.eventually (W.finite_toSet.isClosed.isOpen_compl.mem_nhds hzW)
  have hFd : deriv F 0 ≠ 0 := fun h => hf.deriv_ne 0 h00 (by rw [hder.self_of_nhds, h, mul_zero])
  have hFd' : ∀ᶠ ζ in 𝓝 (0 : ℂ), deriv F ζ ≠ 0 := hFa.deriv.continuousAt.eventually_ne hFd
  -- half-plane coordinates of the densities
  set g₀ : ℂ → ℂ := fun ζ => (1 + F ζ) / (1 - F ζ) with hg₀
  set gD : ℂ → ℂ := fun ζ => (1 + ζ) / (1 - ζ) with hgD
  set y : ℂ → ℂ → ℂ := fun w ζ => mob (-w) (F ζ) with hy
  set gw : ℂ → ℂ → ℂ := fun w ζ => -Complex.log (y w ζ / y w 0) - Complex.log (y w 0) with hgw
  have ld0 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ld g₀ ζ = Real.log (‖deriv F ζ‖ * (2 / (1 - ‖F ζ‖ ^ 2))) := by
    filter_upwards [hFe, hFb] with ζ h2 h3 using (ld_disk h2.differentiableAt h3).2.1
  have ldD : ∀ᶠ ζ in 𝓝 (0 : ℂ), ld gD ζ = Real.log (2 / (1 - ‖ζ‖ ^ 2)) := by
    filter_upwards [hball] with ζ h2
    have := (ld_disk (F := fun ζ => ζ) (ζ := ζ) differentiableAt_id (mem_ball_zero_iff.1 h2)).2.1
    rw [hgD, this]; simp
  have hya : ∀ w ∈ W, AnalyticAt ℂ (y w) 0 := fun w hw => by
    have h2 : AnalyticAt ℂ (mob (-w)) (F 0) := by
      rw [hF0]
      exact (differentiableOn_mob (by simpa using hWb w hw)).analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀))
    exact h2.comp hFa
  have hy0 : ∀ w ∈ W, y w 0 ≠ 0 := fun w hw => by
    have h2 := pd_pos (hWb w hw) hz₀ fun h => hzW (h ▸ hw)
    rw [pd_eq] at h2; simp only [hy, hF0]; exact norm_pos_iff.1 h2
  have ldw : ∀ w ∈ W, ∀ᶠ ζ in 𝓝 (0 : ℂ), ld (gw w) ζ = ld g₀ ζ + Real.log (kk (pd w (F ζ))) := fun w hw => by
    have h2 : ∀ᶠ ζ in 𝓝 (0 : ℂ), y w ζ / y w 0 ∈ Complex.slitPlane := by
      refine ((hya w hw).continuousAt.div_const _).eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
      change y w 0 / y w 0 ∈ _
      rw [div_self (hy0 w hw)]; exact Complex.one_mem_slitPlane
    filter_upwards [h2, hFe, hFb, hFW, ld0, hFd'] with ζ h2 h3 h4 h5 h6 h7
    have hw1 : ‖-w‖ < 1 := by simpa using hWb w hw
    have h8 := pd_pos (hWb w hw) h4 fun h => h5 (h ▸ hw)
    have h9 : ‖y w ζ‖ = pd w (F ζ) := (pd_eq _ _).symm
    have hyd : HasDerivAt (y w) (((1 - ‖-w‖ ^ 2 : ℝ) : ℂ) / (1 + conj (-w) * F ζ) ^ 2 * deriv F ζ) ζ :=
      (hasDerivAt_mob' hw1 h4).comp ζ h3.differentiableAt.hasDerivAt
    have hy1 : ‖y w ζ‖ < 1 := norm_mob_lt hw1 h4
    have h10 := (ld_punct hyd.differentiableAt (norm_pos_iff.1 (by rw [h9]; exact h8)) hy1 (hy0 w hw) h2).2.1
    rw [hgw, h10, h6, hyd.deriv, h9]
    have hk := one_le_kk h8 (pd_lt_one (hWb w hw) h4)
    have p1 : 0 < 1 - ‖F ζ‖ ^ 2 := by nlinarith [norm_nonneg (F ζ)]
    have p2 := norm_pos_iff.2 h7
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    have hden := norm_pos_iff.2 (mob_den hw1 h4)
    have p3 : 0 < 1 - ‖-w‖ ^ 2 := by nlinarith [norm_nonneg (-w)]
    have h11 := one_sub_mob hw1 h4
    rw [← pd_eq] at h11
    have p4 := neg_log_pos h8 (pd_lt_one (hWb w hw) h4)
    rw [kk, h11, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg p3.le]
    field_simp
  -- the logarithm of the quotient
  have hlogQ : ∀ᶠ ζ in 𝓝 (0 : ℂ), 0 < quo Ω f₀ W (F ζ) ∧
      Real.log (quo Ω f₀ W (F ζ)) = ld gD ζ - ld g₀ ζ - ∑ w ∈ W, (ld (gw w) ζ - ld g₀ ζ) := by
    have h2 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ∀ w ∈ W, ld (gw w) ζ = ld g₀ ζ + Real.log (kk (pd w (F ζ))) :=
      (Filter.eventually_all_finset W).2 ldw
    filter_upwards [h2, hball, hfF, hder, hFb, hFW, ld0, ldD, hFd'] with ζ h2 h3 h4 h5 h6 h7 h8 h9 h10
    have a1 := hf.lam_mul hΩ h3
    rw [h5, ← h4, norm_mul, ← mul_assoc] at a1
    have p1 : 0 < 1 - ‖F ζ‖ ^ 2 := by nlinarith [norm_nonneg (F ζ)]
    have p2 := norm_pos_iff.2 h10
    have p3 : 0 < 1 - ‖ζ‖ ^ 2 := by have := mem_ball_zero_iff.1 h3; nlinarith [norm_nonneg ζ]
    have p4 : ∀ w ∈ W, 0 < kk (pd w (F ζ)) := fun w hw => one_pos.trans_le
      (one_le_kk (pd_pos (hWb w hw) h6 fun h => h7 (h ▸ hw)) (pd_lt_one (hWb w hw) h6))
    have p5 := Finset.prod_pos p4
    have a2 : quo Ω f₀ W (F ζ) = 2 / (1 - ‖ζ‖ ^ 2) / (‖deriv F ζ‖ * (2 / (1 - ‖F ζ‖ ^ 2))) / ∏ w ∈ W, kk (pd w (F ζ)) := by
      rw [quo, ← a1]; field_simp
    have p6 : 0 < 2 / (1 - ‖ζ‖ ^ 2) / (‖deriv F ζ‖ * (2 / (1 - ‖F ζ‖ ^ 2))) := by positivity
    refine ⟨by rw [a2]; positivity, ?_⟩
    rw [a2, Real.log_div p6.ne' p5.ne', Real.log_div (by positivity) (by positivity), Real.log_prod fun w hw => (p4 w hw).ne',
      h8, h9]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [h2 w hw, h8]; ring
  obtain ⟨hQ0, hQ0l⟩ := hlogQ.self_of_nhds
  rw [hF0] at hQ0 hQ0l
  -- the limit of the four-point sums
  have t0 := four_ld (g := g₀) ((analyticAt_const.add hFa).div (analyticAt_const.sub hFa) (one_sub_ne (by rw [hF0]; exact hz₀)))
    (ld_disk hFa.differentiableAt (by rw [hF0]; exact hz₀)).1 (by
      rw [(ld_disk hFa.differentiableAt (by rw [hF0]; exact hz₀)).2.2]
      exact div_ne_zero (mul_ne_zero two_ne_zero hFd) (pow_ne_zero 2 (one_sub_ne (by rw [hF0]; exact hz₀))))
  have hD1 := ld_disk (F := fun ζ => ζ) (ζ := 0) differentiableAt_id (by simp)
  have tD := four_ld (g := gD) ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) (by simp))
    hD1.1 (by rw [hgD, hD1.2.2]; simp)
  have tw : ∀ w ∈ W, Tendsto (fun s : ℝ => four (fun z => ld (gw w) z - ld (gw w) 0) s / s ^ 2) (𝓝[>] 0)
      (𝓝 (Real.exp (ld (gw w) 0) ^ 2)) := fun w hw => by
    have hs0 : y w 0 / y w 0 ∈ Complex.slitPlane := by rw [div_self (hy0 w hw)]; exact Complex.one_mem_slitPlane
    have hy1 : ‖y w 0‖ < 1 := norm_mob_lt (by simpa using hWb w hw) (by rw [hF0]; exact hz₀)
    have h2 := ld_punct (hya w hw).differentiableAt (hy0 w hw) hy1 (hy0 w hw) hs0
    refine four_ld ((((hya w hw).div analyticAt_const (hy0 w hw)).clog hs0).neg.sub analyticAt_const) h2.1 ?_
    rw [hgw, h2.2.2]
    refine neg_ne_zero.2 (div_ne_zero ?_ (hy0 w hw))
    have hw1 : ‖-w‖ < 1 := by simpa using hWb w hw
    have hF1 : ‖F 0‖ < 1 := by rw [hF0]; exact hz₀
    have hyd : HasDerivAt (y w) (((1 - ‖-w‖ ^ 2 : ℝ) : ℂ) / (1 + conj (-w) * F 0) ^ 2 * deriv F 0) 0 :=
      (hasDerivAt_mob' hw1 hF1).comp 0 hFa.differentiableAt.hasDerivAt
    have p3 : 0 < 1 - ‖-w‖ ^ 2 := by nlinarith [norm_nonneg (-w)]
    rw [hyd.deriv]
    exact mul_ne_zero (div_ne_zero (by exact_mod_cast p3.ne') (pow_ne_zero 2 (mob_den hw1 hF1))) hFd
  have tlim := (tD.sub t0).sub (tendsto_finsetSum W fun w hw => (tw w hw).sub t0)
  have hle : Real.exp (ld gD 0) ^ 2 - Real.exp (ld g₀ 0) ^ 2 -
      ∑ w ∈ W, (Real.exp (ld (gw w) 0) ^ 2 - Real.exp (ld g₀ 0) ^ 2) ≤ 0 := by
    refine le_of_tendsto tlim ?_
    have hneg : ∀ᶠ ζ in 𝓝 (0 : ℂ), (ld gD ζ - ld gD 0) - (ld g₀ ζ - ld g₀ 0) -
        ∑ w ∈ W, ((ld (gw w) ζ - ld (gw w) 0) - (ld g₀ ζ - ld g₀ 0)) ≤ 0 := by
      filter_upwards [hlogQ, hFc.eventually hmax] with ζ h2 h3
      have h4 := Real.log_le_log h2.1 h3
      rw [h2.2, hQ0l] at h4
      have h5 : ∑ w ∈ W, ((ld (gw w) ζ - ld (gw w) 0) - (ld g₀ ζ - ld g₀ 0)) =
          ∑ w ∈ W, (ld (gw w) ζ - ld g₀ ζ) - ∑ w ∈ W, (ld (gw w) 0 - ld g₀ 0) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ => by ring
      rw [h5]; linarith
    have hu : ∀ u : ℂ, ∀ᶠ s : ℝ in 𝓝[>] 0, (ld gD (u * s) - ld gD 0) - (ld g₀ (u * s) - ld g₀ 0) -
        ∑ w ∈ W, ((ld (gw w) (u * s) - ld (gw w) 0) - (ld g₀ (u * s) - ld g₀ 0)) ≤ 0 := fun u =>
      (tendsto_rot u).eventually hneg
    filter_upwards [hu 1, hu (-1), hu Complex.I, hu (-Complex.I), self_mem_nhdsWithin] with s h2 h3 h4 h5 (hs : 0 < s)
    rw [one_mul] at h2; rw [neg_one_mul] at h3; rw [neg_mul] at h5
    have h6 : ∑ w ∈ W, (four (fun z => ld (gw w) z - ld (gw w) 0) s / s ^ 2 - four (fun z => ld g₀ z - ld g₀ 0) s / s ^ 2) =
        (∑ w ∈ W, ((ld (gw w) s - ld (gw w) 0) - (ld g₀ s - ld g₀ 0)) +
         ∑ w ∈ W, ((ld (gw w) (-s) - ld (gw w) 0) - (ld g₀ (-s) - ld g₀ 0)) +
         ∑ w ∈ W, ((ld (gw w) (Complex.I * s) - ld (gw w) 0) - (ld g₀ (Complex.I * s) - ld g₀ 0)) +
         ∑ w ∈ W, ((ld (gw w) (-(Complex.I * s)) - ld (gw w) 0) - (ld g₀ (-(Complex.I * s)) - ld g₀ 0))) / s ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [four]; ring
    rw [h6, ← sub_div, ← sub_div]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    simp only [four]
    linarith
  -- the contradiction
  have hD2 : ld gD 0 = Real.log 2 := by rw [ldD.self_of_nhds]; simp
  have hlog1 := Real.log_pos h1
  rw [hQ0l, hD2] at hlog1
  rw [hD2, Real.exp_log two_pos] at hle
  set α := Real.exp (ld g₀ 0) with hα
  have hα0 : 0 < α := Real.exp_pos _
  set x : ℂ → ℝ := fun w => Real.exp (ld (gw w) 0 - ld g₀ 0) with hx
  have hx1 : ∀ w ∈ W, 1 ≤ x w := fun w hw => by
    refine Real.one_le_exp ?_
    rw [(ldw w hw).self_of_nhds, add_sub_cancel_left, hF0]
    exact Real.log_nonneg (one_le_kk (pd_pos (hWb w hw) hz₀ fun h => hzW (h ▸ hw)) (pd_lt_one (hWb w hw) hz₀))
  have hxα : ∀ w, Real.exp (ld (gw w) 0) = α * x w := fun w => by rw [hα, hx, ← Real.exp_add]; ring_nf
  have h3 : α * ∏ w ∈ W, x w < 2 := by
    rw [hα, hx, ← Real.exp_sum, ← Real.exp_add, ← Real.lt_log_iff_exp_lt two_pos]; linarith
  have h4 := one_add_sum_le_prod W (x := fun w => x w ^ 2) fun w hw => one_le_pow₀ (hx1 w hw)
  rw [Finset.prod_pow] at h4
  have h5 : ∑ w ∈ W, (Real.exp (ld (gw w) 0) ^ 2 - α ^ 2) = α ^ 2 * ∑ w ∈ W, (x w ^ 2 - 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by rw [hxα]; ring
  rw [h5] at hle
  have h6 : 0 < α * ∏ w ∈ W, x w := mul_pos hα0 (Finset.prod_pos fun w hw => one_pos.trans_le (hx1 w hw))
  have h7 : (α * ∏ w ∈ W, x w) ^ 2 < 4 := by nlinarith
  rw [mul_pow] at h7
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg α)]

end PartL

section PartN

open Set Filter Topology Metric
open scoped Real ComplexConjugate ENNReal

lemma cuspChart_id_compl : (({0} ∪ (ball (0 : ℂ) 1)ᶜ)ᶜ : Set ℂ) = ball (0 : ℂ) 1 \ {0} := by ext; simp [and_comm]

/-- The density of the punctured disk. -/
lemma lam_punct {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) (h0 : t ≠ 0) :
    lam (ball (0 : ℂ) 1 \ {0}) t = 1 / (‖t‖ * -Real.log ‖t‖) := by
  have h1 := cuspChart_id.lam_mul (isClosed_singleton.union isOpen_ball.isClosed_compl) ht h0
  rw [cuspChart_id_compl] at h1
  simpa using h1

lemma continuousAt_kk {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : ContinuousAt kk δ := by
  have := neg_log_pos h0 h1
  unfold kk
  exact (by fun_prop : ContinuousAt (fun δ : ℝ => 1 - δ ^ 2) δ).div
    ((by fun_prop : ContinuousAt (fun δ : ℝ => 2 * δ) δ).mul (Real.continuousAt_log h0.ne').neg) (by positivity)

lemma continuousAt_pd {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) : ContinuousAt (pd w) z := by
  have h : 1 - conj w * z ≠ 0 := fun h => by
    have h1 : ‖conj w * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_nonneg w, norm_nonneg z]
  unfold pd
  exact (by fun_prop : ContinuousAt (fun z => ‖w - z‖) z).div (by fun_prop) (norm_ne_zero_iff.2 h)

/-- Behaviour of the quotient at the punctures. -/
lemma quo_near_puncture {Ω : Set ℂ} {f₀ : ℂ → ℂ} {W : Finset ℂ} (hWb : ∀ w ∈ W, ‖w‖ < 1) {w : ℂ} (hw : w ∈ W) {ε : ℝ}
    (hε : 0 < ε) (hd : DifferentiableOn ℂ f₀ (ball w ε)) (hm : ∀ z ∈ ball w ε, z ≠ w → f₀ z ∈ Ω) {y : ℝ} (hy : 1 < y) :
    ∀ᶠ z in 𝓝[≠] w, quo Ω f₀ W z < y := by
  have hw1 := hWb w hw
  have hw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hdw : ‖1 - conj w * w‖ = 1 - ‖w‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg hw2.le]
  set d : ℂ → ℝ := fun z => ‖1 - conj w * z‖ with hddef
  have hdc : Tendsto d (𝓝[≠] w) (𝓝 (1 - ‖w‖ ^ 2)) := by
    have : Continuous d := by fun_prop
    rw [← hdw]; exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun z => -Real.log ‖z - w‖) (𝓝[≠] w) atTop := by
    have h1 : Tendsto (fun z : ℂ => ‖z - w‖) (𝓝[≠] w) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun z : ℂ => ‖z - w‖ := by fun_prop
        simpa using this.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := w) (s := {w}ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with z hz using norm_pos_iff.2 (sub_ne_zero.2 hz)
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  -- the bound, and its limit
  have hB : Tendsto (fun z => d z / (1 - ‖w‖ ^ 2) * (1 + (Real.log (d z) - Real.log ε) / (-Real.log ‖z - w‖ + Real.log ε)))
      (𝓝[≠] w) (𝓝 ((1 - ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2) * (1 + 0))) := by
    refine (hdc.div_const _).mul (tendsto_const_nhds.add ?_)
    exact Tendsto.div_atTop (((Real.continuousAt_log hw2.ne').tendsto.comp hdc).sub_const _)
      (tendsto_atTop_add_const_right _ _ hl)
  rw [div_self hw2.ne', add_zero, mul_one] at hB
  have hWn : ∀ᶠ z in 𝓝[≠] w, z ∉ W := by
    have h1 : ((W.erase w : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 w :=
      (W.erase w).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with z h2 h3 h4
    exact h2 (by simpa using ⟨h4, h3⟩)
  have hz1 : ∀ᶠ z in 𝓝[≠] w, ‖z‖ < 1 :=
    (continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hw1
  filter_upwards [hB.eventually_lt_const hy, hWn, hz1, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w hε)]
    with z h1 h2 h3 h4 h5
  refine lt_of_le_of_lt ?_ h1
  have h4 : z ≠ w := h4
  have hzw : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 h4)
  have hzε : ‖z - w‖ < ε := by rw [← dist_eq_norm]; exact h5
  have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hdz : 0 < d z := by
    have := norm_pos_iff.2 (mob_den (a := -w) (by simpa using hw1) h3)
    simp only [map_neg, neg_mul, ← sub_eq_add_neg] at this; exact this
  -- bound for the density
  have hN : lam Ω (f₀ z) * ‖deriv f₀ z‖ * (‖z - w‖ * -Real.log (‖z - w‖ / ε)) ≤ 1 := by
    have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have hmk : ∀ t ∈ ball (0 : ℂ) 1 \ {0}, w + ε * t ∈ ball w ε ∧ w + ε * t ≠ w := fun t ht => by
      constructor
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
        have := mem_ball_zero_iff.1 ht.1; nlinarith
      · simpa [hε.ne'] using ht.2
    have hO : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
    have htm : (z - w) / ε ∈ ball (0 : ℂ) 1 \ {0} := by
      refine ⟨?_, div_ne_zero (sub_ne_zero.2 h4) hε0⟩
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le, div_lt_one hε]; exact hzε
    have h6 := lam_comp_le (Y := Ω) hO (h := fun t => f₀ (w + ε * t)) (hd.comp (by fun_prop) fun t ht => (hmk t ht).1)
      (fun t ht => hm _ (hmk t ht).1 (hmk t ht).2) htm
    have h7 : w + ε * ((z - w) / ε) = z := by field_simp; ring
    have h8 : HasDerivAt (fun t : ℂ => f₀ (w + ε * t)) (deriv f₀ z * ε) ((z - w) / ε) := by
      refine HasDerivAt.comp (h₂ := f₀) _ ?_ (by simpa using ((hasDerivAt_id' ((z - w) / (ε : ℂ))).const_mul (ε : ℂ)).const_add w)
      rw [h7]; exact (hd.differentiableAt (isOpen_ball.mem_nhds h5)).hasDerivAt
    rw [h8.deriv, h7, lam_punct htm.1 htm.2, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le] at h6
    have h9 := neg_log_pos (div_pos hzw hε) ((div_lt_one hε).2 hzε)
    rw [le_div_iff₀ (by positivity)] at h6
    calc _ = lam Ω (f₀ z) * (‖deriv f₀ z‖ * ε) * (‖z - w‖ / ε * -Real.log (‖z - w‖ / ε)) := by field_simp
      _ ≤ 1 := h6
  have hlε : 0 < -Real.log ‖z - w‖ + Real.log ε := by
    have h9 := neg_log_pos (div_pos hzw hε) ((div_lt_one hε).2 hzε)
    rw [Real.log_div hzw.ne' hε.ne'] at h9; linarith
  rw [Real.log_div hzw.ne' hε.ne', show ∀ a b : ℝ, -(a - b) = -a + b from fun a b => by ring] at hN
  set N := lam Ω (f₀ z) * ‖deriv f₀ z‖
  have hN0 : 0 ≤ N := mul_nonneg (lam_nonneg _ _) (norm_nonneg _)
  have hk1 : ∀ x ∈ W, 1 ≤ kk (pd x z) := fun x hx =>
    one_le_kk (pd_pos (hWb x hx) h3 fun h => h2 (h ▸ hx)) (pd_lt_one (hWb x hx) h3)
  have hkw : 0 < kk (pd w z) := one_pos.trans_le (hk1 w hw)
  have hprod : kk (pd w z) ≤ ∏ x ∈ W, kk (pd x z) := by
    rw [← Finset.mul_prod_erase W _ hw]
    refine le_mul_of_one_le_right hkw.le ?_
    have := one_add_sum_le_prod (W.erase w) (x := fun x => kk (pd x z)) fun x hx => hk1 x (Finset.mem_of_mem_erase hx)
    have h9 := Finset.sum_nonneg fun x (hx : x ∈ W.erase w) => sub_nonneg.2 (hk1 x (Finset.mem_of_mem_erase hx))
    linarith
  have hpdw : pd w z = ‖z - w‖ / d z := by rw [pd, norm_sub_rev]
  have hpdp := pd_pos hw1 h3 h4
  have h1m : 1 - pd w z ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / d z ^ 2 := by
    have := one_sub_mob (a := -w) (by simpa using hw1) h3
    rw [← pd_eq, norm_neg, map_neg, neg_mul, ← sub_eq_add_neg] at this; exact this
  have hlm : -Real.log (pd w z) = -Real.log ‖z - w‖ + Real.log (d z) := by
    rw [hpdw, Real.log_div hzw.ne' hdz.ne']; ring
  have hlm0 := neg_log_pos hpdp (pd_lt_one hw1 h3)
  have hkf : (1 - ‖z‖ ^ 2) / 2 / kk (pd w z) = d z / (1 - ‖w‖ ^ 2) * (‖z - w‖ * -Real.log (pd w z)) := by
    rw [kk, h1m]; nth_rewrite 1 [hpdw]; field_simp
  calc quo Ω f₀ W z ≤ N * ((1 - ‖z‖ ^ 2) / 2) / kk (pd w z) := by rw [quo]; gcongr
    _ = d z / (1 - ‖w‖ ^ 2) * (N * (‖z - w‖ * -Real.log (pd w z))) := by rw [mul_div_assoc, hkf]; ring
    _ = d z / (1 - ‖w‖ ^ 2) * (N * (‖z - w‖ * (-Real.log ‖z - w‖ + Real.log ε)) *
          (-Real.log (pd w z) / (-Real.log ‖z - w‖ + Real.log ε))) := by field_simp
    _ ≤ d z / (1 - ‖w‖ ^ 2) * (1 * (-Real.log (pd w z) / (-Real.log ‖z - w‖ + Real.log ε))) := by gcongr
    _ = _ := by rw [hlm]; field_simp; ring

/-- **The finite comparison** in the proof of Lemma 3.1: `ω ≤ σ`, for a map `f₀` defined beyond the closed disk
(so that no boundary behaviour of an extremal metric is needed). -/
theorem compare_finite {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩu : ∀ y ∈ Ω, ∃ f, Univ Ω f ∧ f 0 = y) {U : Set ℂ} (hU : IsOpen U)
    (hUb : closedBall (0 : ℂ) 1 ⊆ U) {f₀ : ℂ → ℂ} (hf₀ : DifferentiableOn ℂ f₀ U) (hd : ∀ z ∈ U, deriv f₀ z ≠ 0)
    {W : Finset ℂ} (hW : ∀ z ∈ closedBall (0 : ℂ) 1, f₀ z ∈ Ω ↔ z ∉ W) (hWb : ∀ w ∈ W, ‖w‖ < 1) {z : ℂ} (hz : ‖z‖ < 1)
    (hzW : z ∉ W) : quo Ω f₀ W z ≤ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  set q : ℂ → ℝ := fun z => if z ∈ W then 1 else quo Ω f₀ W z with hq
  have hN : ∀ x ∈ closedBall (0 : ℂ) 1, x ∉ W → ContinuousAt (fun z => lam Ω (f₀ z) * ‖deriv f₀ z‖) x := fun x hx hxW => by
    obtain ⟨f, hf, hf0⟩ := hΩu (f₀ x) ((hW x hx).2 hxW)
    have h1 := (hf.lam_cont hΩ h00).1
    rw [hf0] at h1
    have h2 := (hf₀.differentiableAt (hU.mem_nhds (hUb hx))).continuousAt
    have h3 := ((hf₀.deriv hU).differentiableAt (hU.mem_nhds (hUb hx))).continuousAt
    exact (ContinuousAt.comp (g := lam Ω) h1 h2).mul h3.norm
  have hWc : ∀ x ∉ W, ∀ᶠ z in 𝓝 x, z ∉ W := fun x hx => W.finite_toSet.isClosed.isOpen_compl.mem_nhds hx
  have husc : UpperSemicontinuousOn q (closedBall 0 1) := by
    intro x hx y hy
    by_cases hxW : x ∈ W
    · have hy1 : 1 < y := by simpa [hq, hxW] using hy
      have hx1 := hWb x hxW
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ((isOpen_ball (x := (0 : ℂ)) (ε := 1)).inter
        ((W.erase x).finite_toSet.isClosed.isOpen_compl)) x ⟨mem_ball_zero_iff.2 hx1, by simp⟩
      have h1 := quo_near_puncture (Ω := Ω) (f₀ := f₀) hWb hxW hε
        (hf₀.mono fun z hz => hUb (ball_subset_closedBall (hb hz).1))
        (fun z hz hne => (hW z (ball_subset_closedBall (hb hz).1)).2 fun h => (hb hz).2 (by simpa using ⟨h, hne⟩)) hy1
      refine nhdsWithin_le_nhds ?_
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with z h2
      by_cases hzW : z ∈ W
      · simpa [hq, hzW] using hy1
      · have : z ≠ x := fun h => hzW (h ▸ hxW)
        simpa [hq, hzW] using h2 this
    · have hyq : quo Ω f₀ W x < y := by simpa [hq, hxW] using hy
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hx1 | hx1
      · -- interior point: continuity
        have h2 : ContinuousAt (quo Ω f₀ W) x := by
          unfold quo
          refine ((hN x hx hxW).mul (by fun_prop)).div ?_ ?_
          · refine tendsto_finsetProd W fun w hw => ?_
            have h3 := pd_pos (hWb w hw) hx1 fun h => hxW (h ▸ hw)
            exact ContinuousAt.comp (g := kk) (continuousAt_kk h3 (pd_lt_one (hWb w hw) hx1))
              (continuousAt_pd (hWb w hw) hx1.le)
          · exact Finset.prod_ne_zero_iff.2 fun w hw => (one_pos.trans_le (one_le_kk
              (pd_pos (hWb w hw) hx1 fun h => hxW (h ▸ hw)) (pd_lt_one (hWb w hw) hx1))).ne'
        refine nhdsWithin_le_nhds ?_
        filter_upwards [h2.eventually_lt_const hyq, hWc x hxW] with z h3 h4
        simpa [hq, h4] using h3
      · -- boundary point
        have h0y : 0 < y := by
          have : quo Ω f₀ W x = 0 := by simp [quo, hx1]
          rwa [this] at hyq
        have h2 : ContinuousAt (fun z => lam Ω (f₀ z) * ‖deriv f₀ z‖ * ((1 - ‖z‖ ^ 2) / 2)) x :=
          (hN x hx hxW).mul (by fun_prop)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (h2.eventually_lt_const (u := y) (by simp only [hx1]; simpa using h0y)),
          mem_nhdsWithin_of_mem_nhds (hWc x hxW), self_mem_nhdsWithin] with z h3 h4 h5
        simp only [hq, h4, ite_false]
        have h3 : lam Ω (f₀ z) * ‖deriv f₀ z‖ * ((1 - ‖z‖ ^ 2) / 2) < y := h3
        have h4 : z ∉ W := h4
        rcases (mem_closedBall_zero_iff.1 h5).lt_or_eq with hz1 | hz1
        · refine lt_of_le_of_lt ?_ h3
          have h6 : 1 ≤ ∏ w ∈ W, kk (pd w z) := by
            have hk1 : ∀ w ∈ W, 1 ≤ kk (pd w z) := fun w hw =>
              one_le_kk (pd_pos (hWb w hw) hz1 fun h => h4 (h ▸ hw)) (pd_lt_one (hWb w hw) hz1)
            have h7 := one_add_sum_le_prod W hk1
            have h8 := Finset.sum_nonneg fun w (hw : w ∈ W) => sub_nonneg.2 (hk1 w hw)
            linarith
          have h9 : 0 ≤ lam Ω (f₀ z) * ‖deriv f₀ z‖ * ((1 - ‖z‖ ^ 2) / 2) :=
            mul_nonneg (mul_nonneg (lam_nonneg _ _) (norm_nonneg _)) (by nlinarith [norm_nonneg z])
          exact div_le_self h9 h6
        · have : quo Ω f₀ W z = 0 := by simp [quo, hz1]
          rw [this]; exact h0y
  obtain ⟨z₀, hz₀, hmax⟩ := husc.exists_isMaxOn ⟨0, mem_closedBall_self zero_le_one⟩ (isCompact_closedBall _ _)
  have h1 : 1 < q z₀ := by
    have h2 := hmax (mem_closedBall_zero_iff.2 hz.le)
    have h3 : q z ≤ q z₀ := h2
    have h4 : q z = quo Ω f₀ W z := by simp [hq, hzW]
    rw [h4] at h3; linarith
  have hz₀W : z₀ ∉ W := fun h => by simp [hq, h] at h1
  have hq0 : q z₀ = quo Ω f₀ W z₀ := by simp [hq, hz₀W]
  have hz₀1 : ‖z₀‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz₀) fun h => ?_
    rw [hq0] at h1; simp [quo, h] at h1; linarith
  obtain ⟨f, hf, hf0⟩ := hΩu (f₀ z₀) ((hW z₀ hz₀).2 hz₀W)
  refine quo_no_max hΩ hf hWb hz₀1 hz₀W (hf₀.analyticAt (hU.mem_nhds (hUb hz₀))) (hd _ (hUb hz₀)) hf0 (hq0 ▸ h1) ?_
  filter_upwards [hWc z₀ hz₀W, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀1)] with z' h2 h3
  have h4 : q z' ≤ q z₀ := hmax (ball_subset_closedBall h3)
  have h5 : q z' = quo Ω f₀ W z' := ite_eq_right h2
  rwa [h5, hq0] at h4

end PartN

section PartO

open Set Filter Topology Metric MeasureTheory
open scoped Real ComplexConjugate ENNReal

/-! ## 17. The universal covering: deck transformations, fundamental domain, unfolding -/

variable {X : Set ℂ} {P : ℂ → ℂ} {v : ℂ}

/-- Deck transformations are isometries of the disk. -/
lemma Univ.deck (h : Univ X P) {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) (hab : P b = P a) :
    ∃ γ : ℂ → ℂ, DifferentiableOn ℂ γ (ball 0 1) ∧ MapsTo γ (ball 0 1) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, P (γ z) = P z) ∧ γ a = b ∧ InjOn γ (ball 0 1) ∧
      ∀ x ∈ ball (0 : ℂ) 1, ∀ y ∈ ball (0 : ℂ) 1, pd (γ x) (γ y) = pd x y := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h.lift P h.diff h.maps a ha b hb hab
  obtain ⟨σ, k1, k2, k3, k4⟩ := h.lift P h.diff h.maps b hb a ha hab.symm
  have hid : EqOn (fun z => σ (γ z)) (fun z => z) (ball 0 1) :=
    h.lift_unique (F := fun z => σ (γ z)) (G := fun z => z) (k1.comp h1 h2) differentiableOn_id (fun z hz => k2 (h2 hz))
      (fun z hz => by rw [k3 _ (h2 hz), h3 z hz]) ha (by simp only [h4, k4])
  refine ⟨γ, h1, h2, h3, h4, fun x hx y hy hxy => ?_, fun x hx y hy => le_antisymm (pd_le h1 h2 hx hy) ?_⟩
  · have a1 : σ (γ x) = x := hid hx
    have a2 : σ (γ y) = y := hid hy
    rw [← a1, ← a2, hxy]
  · have a1 : σ (γ x) = x := hid hx
    have a2 : σ (γ y) = y := hid hy
    have := pd_le k1 k2 (h2 hx) (h2 hy)
    rwa [a1, a2] at this

def fib (P : ℂ → ℂ) (v : ℂ) : Set ℂ := {w | w ∈ ball (0 : ℂ) 1 ∧ P w = v}

lemma Univ.fib_finite (h : Univ X P) (v : ℂ) {r : ℝ} (hr : r < 1) : (fib P v ∩ closedBall 0 r).Finite := by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall (0 : ℂ) r)
    inter_subset_right
  have hx1 : x ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr hx
  obtain ⟨V, hV, hxV, -, hinj⟩ := h.local_inj hx1
  have hf := accPt_iff_frequently.1 hacc
  have hPx : P x = v := by
    by_contra hne
    have h1 := (h.diff.differentiableAt (isOpen_ball.mem_nhds hx1)).continuousAt.eventually_ne hne
    obtain ⟨y, ⟨-, hy⟩, hy'⟩ := (hf.and_eventually h1).exists
    exact hy' hy.1.2
  obtain ⟨y, ⟨hyx, hy⟩, hy'⟩ := (hf.and_eventually (hV.mem_nhds hxV)).exists
  exact hyx (hinj hy' hxV (by rw [hPx]; exact hy.1.2))

lemma Univ.fib_countable (h : Univ X P) (v : ℂ) : (fib P v).Countable := by
  refine (countable_iUnion fun n : ℕ => (h.fib_finite v (r := 1 - 1 / ((n : ℝ) + 1)) (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)).countable).mono fun w hw => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball_zero_iff.1 hw.1))
  exact mem_iUnion.2 ⟨n, hw, mem_closedBall_zero_iff.2 (by linarith)⟩

/-- A fundamental domain, cut into countably many pieces. -/
lemma Univ.exists_pieces (h : Univ X P) (hs : ∀ x ∈ X, ∃ z ∈ ball (0 : ℂ) 1, P z = x) :
    ∃ S : ℕ → Set ℂ, (∀ n, MeasurableSet (S n)) ∧ (∀ n, S n ⊆ ball 0 1) ∧ (∀ n, InjOn P (S n)) ∧
      (∀ m n, m ≠ n → Disjoint (P '' S m) (P '' S n)) ∧ ⋃ n, P '' S n = X := by
  choose! V hVo hzV hVb hVi using fun a (ha : a ∈ ball (0 : ℂ) 1) => h.local_inj ha
  obtain ⟨T, hTb, hTc, hT⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := ball (0 : ℂ) 1) (f := V)
    fun x hx => mem_nhdsWithin_of_mem_nhds ((hVo x hx).mem_nhds (hzV x hx))
  have hTn : T.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have := hT h00; simp [hne] at this
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTn
  have hfb : ∀ n, f n ∈ ball (0 : ℂ) 1 := fun n => hTb (hf ▸ mem_range_self n)
  set B : ℕ → Set ℂ := fun n => V (f n)
  have hBb : ∀ n, B n ⊆ ball 0 1 := fun n => hVb _ (hfb n)
  have hBi : ∀ n, InjOn P (B n) := fun n => hVi _ (hfb n)
  have hBm : ∀ n, MeasurableSet (P '' B n) := fun n => measurableSet_image_holo (hVo _ (hfb n)).measurableSet
    (fun z hz => h.diff.differentiableAt (isOpen_ball.mem_nhds (hBb n hz))) (hBi n)
  set D := disjointed fun n => P '' B n with hD
  have hDm : ∀ n, MeasurableSet (D n) := fun n => MeasurableSet.disjointed hBm n
  have hDs : ∀ n, D n ⊆ P '' B n := fun n => disjointed_subset _ n
  classical
  have hPm : Measurable ((ball (0 : ℂ) 1).piecewise P fun _ => 0) :=
    ContinuousOn.measurable_piecewise h.diff.continuousOn continuousOn_const measurableSet_ball
  have hSD : ∀ n, P '' (B n ∩ ((ball (0 : ℂ) 1).piecewise P fun _ => 0) ⁻¹' D n) = D n := fun n => by
    ext x; constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      rwa [mem_preimage, piecewise_eq_of_mem _ _ _ (hBb n hz)] at hz'
    · intro hx
      obtain ⟨z, hz, rfl⟩ := hDs n hx
      exact ⟨z, ⟨hz, by rwa [mem_preimage, piecewise_eq_of_mem _ _ _ (hBb n hz)]⟩, rfl⟩
  refine ⟨fun n => B n ∩ ((ball (0 : ℂ) 1).piecewise P fun _ => 0) ⁻¹' D n,
    fun n => (hVo _ (hfb n)).measurableSet.inter (hPm (hDm n)), fun n => inter_subset_left.trans (hBb n),
    fun n => (hBi n).mono inter_subset_left, fun m n hmn => ?_, ?_⟩
  · rw [hSD, hSD]; exact disjoint_disjointed _ hmn
  · simp only [hSD]
    rw [hD, iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun n => ?_) fun x hx => ?_
    · rintro _ ⟨z, hz, rfl⟩; exact h.maps (hBb n hz)
    · obtain ⟨z, hz, rfl⟩ := hs x hx
      have h1 := hT hz
      rw [hf] at h1
      simp only [mem_range, iUnion_exists, iUnion_iUnion_eq', mem_iUnion] at h1
      obtain ⟨n, hn⟩ := h1
      exact mem_iUnion.2 ⟨n, z, hn, rfl⟩

/-- The square of the density of the disk. -/
noncomputable def dsq (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal ((2 / (1 - ‖z‖ ^ 2)) ^ 2)

lemma measurable_dsq : Measurable dsq := by unfold dsq; fun_prop

/-- **Unfolding.** -/
theorem Univ.unfold (h : Univ X P) (hX : IsOpen X) (hs : ∀ x ∈ X, ∃ z ∈ ball (0 : ℂ) 1, P z = x) (h0 : P 0 = v)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k) {H : ℂ → ℝ≥0∞}
    (hH : ∀ z ∈ ball (0 : ℂ) 1, H (P z) ≤ ∑' w : fib P v, k (pd w z)) :
    ∫⁻ x in X, H x * ENNReal.ofReal (lam X x ^ 2) ≤ ∫⁻ z in ball (0 : ℂ) 1, k ‖z‖ * dsq z := by
  obtain ⟨S, hSm, hSb, hSi, hSd, hSX⟩ := h.exists_pieces hs
  have : Countable (fib P v) := (h.fib_countable v).to_subtype
  have hdP : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ P z := fun z hz => h.diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have hdeck : ∀ w : fib P v, ∃ γ : ℂ → ℂ, DifferentiableOn ℂ γ (ball 0 1) ∧ MapsTo γ (ball 0 1) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, P (γ z) = P z) ∧ γ w = 0 ∧ InjOn γ (ball 0 1) ∧
      ∀ x ∈ ball (0 : ℂ) 1, ∀ y ∈ ball (0 : ℂ) 1, pd (γ x) (γ y) = pd x y := fun w =>
    h.deck w.2.1 h00 (by rw [h0, w.2.2])
  choose γ g1 g2 g3 g4 g5 g6 using hdeck
  have hdγ : ∀ w, ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (γ w) z := fun w z hz =>
    (g1 w).differentiableAt (isOpen_ball.mem_nhds hz)
  -- the deck transformations preserve the metric
  have hiso : ∀ w, ∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv (γ w) z‖ ^ 2) * dsq (γ w z) = dsq z := fun w z hz => by
    have e1 := h.lam_mul hX (g2 w hz)
    have e2 := h.lam_mul hX hz
    have h3 : HasDerivAt P (deriv P (γ w z) * deriv (γ w) z) z := by
      refine (HasDerivAt.comp (h₂ := P) z (hdP _ (g2 w hz)).hasDerivAt (hdγ w z hz).hasDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using (g3 w y hy).symm
    rw [h3.deriv, norm_mul, ← g3 w z hz, ← mul_assoc, e1] at e2
    rw [dsq, dsq, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_comm ‖_‖, e2]
  have hpdm : ∀ w : ℂ, Measurable fun z => k (pd w z) := fun w => hk.comp (by unfold pd; fun_prop)
  calc ∫⁻ x in X, H x * ENNReal.ofReal (lam X x ^ 2)
      = ∑' n, ∫⁻ x in P '' S n, H x * ENNReal.ofReal (lam X x ^ 2) := by
        rw [← lintegral_iUnion (fun n => measurableSet_image_holo (hSm n) (fun z hz => hdP z (hSb n hz)) (hSi n))
          (fun m n hmn => hSd m n hmn), hSX]
    _ = ∑' n, ∫⁻ z in S n, H (P z) * dsq z := by
        congr 1; ext n
        rw [lintegral_image_holo (hSm n) (fun z hz => hdP z (hSb n hz)) (hSi n)]
        refine setLIntegral_congr_fun (hSm n) fun z hz => ?_
        have e1 := h.lam_mul hX (hSb n hz)
        simp only [dsq]
        rw [← e1, mul_pow, ENNReal.ofReal_mul (by positivity)]; ring
    _ ≤ ∑' n, ∫⁻ z in S n, ∑' w : fib P v, k (pd w z) * dsq z := by
        refine _root_.tsum_le_tsum fun n => setLIntegral_mono' (hSm n) fun z hz => ?_
        rw [ENNReal.tsum_mul_right]
        gcongr
        exact hH z (hSb n hz)
    _ = ∑' n, ∑' w : fib P v, ∫⁻ z in γ w '' S n, k ‖z‖ * dsq z := by
        congr 1; ext n
        rw [lintegral_tsum (f := fun (w : fib P v) z => k (pd w z) * dsq z) fun w => ((hpdm w).mul measurable_dsq).aemeasurable]
        congr 1; ext w
        rw [lintegral_image_holo (hSm n) (fun z hz => hdγ w z (hSb n hz)) ((g5 w).mono (hSb n))]
        refine setLIntegral_congr_fun (hSm n) fun z hz => ?_
        have hzb := hSb n hz
        have e1 := g6 w w w.2.1 z hzb
        rw [g4, pd_zero] at e1
        rw [e1, ← hiso w z hzb]; ring
    _ = ∑' q : ℕ × fib P v, ∫⁻ z in γ q.2 '' S q.1, k ‖z‖ * dsq z := (_root_.tsum_prod
        (f := fun n (w : fib P v) => ∫⁻ z in γ w '' S n, k ‖z‖ * dsq z)).symm
    _ = ∫⁻ z in ⋃ q : ℕ × fib P v, γ q.2 '' S q.1, k ‖z‖ * dsq z := by
        rw [lintegral_iUnion]
        · exact fun q => measurableSet_image_holo (hSm _) (fun z hz => hdγ _ z (hSb _ hz)) ((g5 _).mono (hSb _))
        · rintro ⟨n, w⟩ ⟨m, w'⟩ hne
          refine Set.disjoint_left.2 ?_
          rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩
          simp only at hz hz' heq
          have hzb := hSb _ hz
          have hzb' := hSb _ hz'
          have hP : P z' = P z := by rw [← g3 w' z' hzb', heq, g3 w z hzb]
          have hnm : n = m := by
            by_contra hnm
            exact Set.disjoint_left.1 (hSd n m hnm) ⟨z, hz, rfl⟩ ⟨z', hz', hP⟩
          subst hnm
          have hzz : z' = z := hSi n hz' hz hP
          subst hzz
          have h5 := h.lift_unique (g1 w') (g1 w) (g2 w') (fun y hy => by rw [g3 w' y hy, g3 w y hy]) hzb heq
          have h6 : γ w' w = 0 := by rw [h5 w.2.1, g4]
          have h7 : (w : ℂ) = w' := g5 w' w.2.1 w'.2.1 (by rw [h6, g4])
          exact hne (by rw [Subtype.ext h7])
    _ ≤ _ := lintegral_mono_set (iUnion_subset fun q => by
        rintro _ ⟨z, hz, rfl⟩; exact g2 _ (hSb _ hz))

/-- `ω ≤ σ`: the pointwise comparison in the universal covering of `X`. -/
theorem Univ.log_ratio_le (h : Univ X P) (hX : IsOpen X) (hΩ : ∀ y ∈ X \ {v}, ∃ f, Univ (X \ {v}) f ∧ f 0 = y)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzv : P z ≠ v) :
    ENNReal.ofReal (Real.log (lam (X \ {v}) (P z) / lam X (P z))) ≤
      ∑' w : fib P v, ENNReal.ofReal (Real.log (kk (pd w z))) := by
  classical
  have hΩo : IsOpen (X \ {v}) := hX.sdiff isClosed_singleton
  have hz1 := mem_ball_zero_iff.1 hz
  rw [tsum_subtype (fib P v) fun w => ENNReal.ofReal (Real.log (kk (pd w z)))]
  set T := ∑' w, (fib P v).indicator (fun w => ENNReal.ofReal (Real.log (kk (pd w z)))) w with hT
  by_cases hTt : T = ⊤
  · rw [hTt]; exact le_top
  have hNpos : 0 < lam (X \ {v}) (P z) := by
    obtain ⟨f, hf, hf0⟩ := hΩ (P z) ⟨h.maps hz, hzv⟩
    have := (hf.lam_cont hΩo h00).2; rwa [hf0] at this
  have hd := norm_pos_iff.2 (h.deriv_ne z hz)
  set L : ℝ → ℝ := fun r => Real.log (lam (X \ {v}) (P z) * ‖deriv P z‖ * ((r ^ 2 - ‖z‖ ^ 2) / (2 * r))) with hL
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hL1 : L 1 = Real.log (lam (X \ {v}) (P z) / lam X (P z)) := by
    have e := h.lam_mul hX hz
    have hlX : lam X (P z) = 2 / (1 - ‖z‖ ^ 2) / ‖deriv P z‖ := by rw [eq_div_iff hd.ne']; exact e
    simp only [hL]; rw [hlX]; congr 1; field_simp
  have hLc : ContinuousAt L 1 := by
    refine ContinuousAt.log ?_ (by simp only [one_pow, mul_one]; positivity)
    have c1 : ContinuousAt (fun r : ℝ => r ^ 2 - ‖z‖ ^ 2) 1 := by fun_prop
    have c2 : ContinuousAt (fun r : ℝ => 2 * r) 1 := by fun_prop
    exact continuousAt_const.mul (c1.div c2 (mul_ne_zero two_ne_zero one_ne_zero))
  rw [← hL1, ← ENNReal.ofReal_toReal hTt]
  refine ENNReal.ofReal_le_ofReal ?_
  have hLt : Tendsto L (𝓝[<] 1) (𝓝 (L 1)) := hLc.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_frequently hLt ?_
  -- good radii
  have hdense : Dense (((fun w : ℂ => ‖w‖) '' fib P v)ᶜ : Set ℝ) := ((h.fib_countable v).image _).dense_compl ℝ
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨l, hl, hlU⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hU
  have hl1 : l < 1 := hl
  obtain ⟨r, hrg, hr⟩ := hdense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (max_lt hl1 hz1 : max l ‖z‖ < 1))
  have hr : max l ‖z‖ < r ∧ r < 1 := hr
  refine ⟨r, hlU ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩, ?_⟩
  have hzr : ‖z‖ < r := (le_max_right _ _).trans_lt hr.1
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  set S := (h.fib_finite v hr.2).toFinset with hS
  have hSmem : ∀ w, w ∈ S ↔ (w ∈ ball (0 : ℂ) 1 ∧ P w = v) ∧ ‖w‖ ≤ r := fun w => by
    rw [hS, Finite.mem_toFinset, mem_inter_iff, mem_closedBall_zero_iff]; rfl
  have hSr : ∀ w ∈ S, ‖w‖ < r := fun w hw => by
    obtain ⟨h1, h2⟩ := (hSmem w).1 hw
    exact lt_of_le_of_ne h2 fun h => hrg ⟨w, h1, h⟩
  have hdiv : ∀ w : ℂ, ‖w‖ < r → ‖w / r‖ < 1 := fun w hw => by rwa [norm_div, hrn, div_lt_one hr0]
  have hmul : ∀ u : ℂ, (r : ℂ) * (u / r) = u := fun u => by field_simp
  have hzS : z ∉ S := fun hzS => hzv ((hSmem z).1 hzS).1.2
  set U' : Set ℂ := (fun u : ℂ => (r : ℂ) * u) ⁻¹' ball 0 1 with hU'
  have hcm := compare_finite (Ω := X \ {v}) hΩo hΩ (U := U') (isOpen_ball.preimage (by fun_prop)) (fun u hu => by
      rw [hU', mem_preimage, mem_ball_zero_iff, norm_mul, hrn]
      have := mem_closedBall_zero_iff.1 hu; nlinarith) (f₀ := fun u => P (r * u))
    (h.diff.comp (by fun_prop) fun u hu => hu) (fun u hu => by
      have h1 := (h.diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
      have h2 := HasDerivAt.comp (h₂ := P) u h1 ((hasDerivAt_id' u).const_mul (r : ℂ))
      rw [Function.comp_def] at h2
      rw [h2.deriv]; exact mul_ne_zero (h.deriv_ne _ hu) (by simpa using hrc))
    (W := S.image fun w => w / r) (fun u hu => by
      have hu1 := mem_closedBall_zero_iff.1 hu
      have hrb : (r : ℂ) * u ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_mul, hrn]; nlinarith
      have hrb' : ‖(r : ℂ) * u‖ ≤ r := by rw [norm_mul, hrn]; nlinarith
      constructor
      · rintro ⟨-, h1⟩ h2
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h2
        rw [hmul] at h1; exact h1 ((hSmem w).1 hw).1.2
      · intro h1
        refine ⟨h.maps hrb, fun h2 => h1 (Finset.mem_image.2 ⟨r * u, (hSmem _).2 ⟨⟨hrb, h2⟩, hrb'⟩, ?_⟩)⟩
        field_simp) (fun u hu => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu; exact hdiv w (hSr w hw)) (hdiv z hzr) (fun hu => by
      obtain ⟨w, hw, hwz⟩ := Finset.mem_image.1 hu
      have : w = z := by have := congrArg (fun u => (r : ℂ) * u) hwz; simpa only [hmul] using this
      exact hzS (this ▸ hw))
  have hder : deriv (fun u => P (r * u)) (z / r) = deriv P z * r := by
    have h1 : HasDerivAt P (deriv P z) (r * (z / r)) := by
      rw [hmul]; exact (h.diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 := HasDerivAt.comp (h₂ := P) (z / r) h1 ((hasDerivAt_id' (z / (r : ℂ))).const_mul (r : ℂ))
    rw [Function.comp_def] at h2
    rw [h2.deriv, mul_one]
  rw [quo, Finset.prod_image fun a _ b _ hab => by
    have := congrArg (fun u => (r : ℂ) * u) hab; simpa only [hmul] using this] at hcm
  simp only [hder, hmul] at hcm
  have hk1 : ∀ w ∈ S, 1 ≤ kk (pd (w / r) (z / r)) ∧ kk (pd (w / r) (z / r)) ≤ kk (pd w z) := fun w hw => by
    have hwr := hdiv w (hSr w hw)
    have hzr' := hdiv z hzr
    have hwz : z ≠ w := fun h => hzS (h ▸ hw)
    have hne : z / r ≠ w / r := fun h => hwz (by
      have := congrArg (fun u => (r : ℂ) * u) h; simpa only [hmul] using this)
    refine ⟨one_le_kk (pd_pos hwr hzr' hne) (pd_lt_one hwr hzr'), ?_⟩
    refine kk_anti (pd_pos ((hSr w hw).trans hr.2) hz1 hwz) ?_ (pd_lt_one hwr hzr')
    have := pd_le (F := fun u => (r : ℂ) * u) (by fun_prop) (fun u hu => by
      rw [mem_ball_zero_iff, norm_mul, hrn]; have := mem_ball_zero_iff.1 hu; nlinarith [norm_nonneg u])
      (mem_ball_zero_iff.2 hwr) (mem_ball_zero_iff.2 hzr')
    simpa only [hmul] using this
  have hprod : 0 < ∏ w ∈ S, kk (pd (w / r) (z / r)) := Finset.prod_pos fun w hw => one_pos.trans_le (hk1 w hw).1
  rw [div_le_one hprod] at hcm
  have hle : lam (X \ {v}) (P z) * ‖deriv P z‖ * ((r ^ 2 - ‖z‖ ^ 2) / (2 * r)) ≤ ∏ w ∈ S, kk (pd w z) := by
    refine le_trans (le_of_eq ?_) (hcm.trans (Finset.prod_le_prod₀ (fun w hw => zero_le_one.trans (hk1 w hw).1)
      fun w hw => (hk1 w hw).2))
    rw [norm_mul, norm_div, hrn]; field_simp
  have hpos : 0 < r ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hk2 : ∀ w ∈ S, 1 ≤ kk (pd w z) := fun w hw => (hk1 w hw).1.trans (hk1 w hw).2
  calc L r ≤ Real.log (∏ w ∈ S, kk (pd w z)) := Real.log_le_log (by positivity) hle
    _ = ∑ w ∈ S, Real.log (kk (pd w z)) := Real.log_prod fun w hw => (one_pos.trans_le (hk2 w hw)).ne'
    _ ≤ T.toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hTt, ENNReal.ofReal_sum_of_nonneg fun w hw => Real.log_nonneg (hk2 w hw)]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun w hw => ?_)) (_root_.sum_le_tsum S)
      rw [indicator_of_mem]; exact ((hSmem w).1 hw).1

end PartO

section PartQ

open Set Filter Topology Metric MeasureTheory
open scoped Real ComplexConjugate ENNReal

/-! ## 18. Lemma 3.1 -/

/-- The distance of the metric `λ_X |dz|`: the infimum of the lengths of the `C¹` paths in `X` from `z` to `v`. -/
noncomputable def hypDist (X : Set ℂ) (z v : ℂ) : ℝ :=
  sInf {ℓ | ∃ γ γ' : ℝ → ℂ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t) ∧
    ContinuousOn γ' (Icc 0 1) ∧ MapsTo γ (Icc 0 1) X ∧ γ 0 = z ∧ γ 1 = v ∧
    ℓ = ∫ t in (0 : ℝ)..1, lam X (γ t) * ‖γ' t‖}

/-- `tanh (D / 2)`. -/
noncomputable def th (D : ℝ) : ℝ := (Real.exp D - 1) / (Real.exp D + 1)

lemma th_bounds {D : ℝ} (hD : 1 ≤ D) : 2 / 5 ≤ th D ∧ th D < 1 ∧ 1 - th D ^ 2 ≤ 4 * Real.exp (-D) := by
  have h1 : 2.7 ≤ Real.exp D := by
    have := Real.exp_le_exp.2 hD; have := Real.exp_one_gt_d9; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [th, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  · rw [th, div_lt_one (by linarith)]; linarith
  · have h2 : 1 - th D ^ 2 = 4 * Real.exp D / (Real.exp D + 1) ^ 2 := by
      have : Real.exp D + 1 ≠ 0 := by linarith
      rw [th]; field_simp; ring
    rw [h2, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma log_lt_of_lt_th {D x : ℝ} (h0 : 0 ≤ x) (hx : x < th D) : Real.log ((1 + x) / (1 - x)) < D := by
  have h2 := Real.exp_pos D
  have h1 : x < 1 := hx.trans (by rw [th, div_lt_one (by linarith)]; linarith)
  rw [th, lt_div_iff₀ (by linarith)] at hx
  rw [Real.log_lt_iff_lt_exp (div_pos (by linarith) (by linarith)), div_lt_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 1000000 in
/-- The distance in `X` is at most the distance in the disk. -/
lemma hypDist_le {X : Set ℂ} {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P (ball 0 1)) (hm : MapsTo P (ball 0 1) X) {w z : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    hypDist X (P z) (P w) ≤ Real.log ((1 + pd w z) / (1 - pd w z)) := by
  have hw1 := mem_ball_zero_iff.1 hw
  have hz1 := mem_ball_zero_iff.1 hz
  have hw2 : ‖-w‖ < 1 := by simpa using hw1
  set ζ := mob (-w) z with hζ
  have hζ1 : ‖ζ‖ < 1 := norm_mob_lt hw2 hz1
  rw [pd_eq, ← hζ]
  set x := ‖ζ‖ with hxd
  have hx0 : 0 ≤ x := norm_nonneg _
  set Q : ℂ → ℂ := fun u => P (mob w u) with hQ
  have hQd : DifferentiableOn ℂ Q (ball 0 1) := hP.comp (differentiableOn_mob hw1) (mapsTo_mob hw1)
  have hQm : MapsTo Q (ball 0 1) X := hm.comp (mapsTo_mob hw1)
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * ζ ∈ ball (0 : ℂ) 1 ∧ ‖((1 - t : ℝ) : ℂ) * ζ‖ = (1 - t) * x := fun t ht => by
    have : ‖((1 - t : ℝ) : ℂ) * ζ‖ = (1 - t) * x := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
    refine ⟨?_, this⟩
    rw [mem_ball_zero_iff, this]; nlinarith [ht.1, ht.2]
  have hden : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - ((1 - t) * x) ^ 2 := fun t ht => by
    have h1 : (1 - t) * x < 1 := by rw [← (hin t ht).2]; exact mem_ball_zero_iff.1 (hin t ht).1
    have h2 : 0 ≤ (1 - t) * x := mul_nonneg (by linarith [ht.2]) hx0
    nlinarith
  set γ : ℝ → ℂ := fun t => Q (((1 - t : ℝ) : ℂ) * ζ) with hγ
  set γ' : ℝ → ℂ := fun t => deriv Q (((1 - t : ℝ) : ℂ) * ζ) * -ζ with hγ'
  have hγd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ) * ζ) (-ζ) t := by
      have := (((hasDerivAt_id' t).const_sub 1).ofReal_comp).mul_const ζ
      simpa using this
    have h2 := (hQd.differentiableAt (isOpen_ball.mem_nhds (hin t ht).1)).hasDerivAt
    have h3 := h2.scomp t h1
    refine (h3.congr_deriv ?_).hasDerivWithinAt
    simp [hγ', mul_comm]
  have hγc : ContinuousOn γ' (Icc 0 1) := by
    refine ContinuousOn.mul (ContinuousOn.comp (t := ball (0 : ℂ) 1) (hQd.deriv isOpen_ball).continuousOn (by fun_prop)
      fun t ht => (hin t ht).1) continuousOn_const
  have hmain : hypDist X (P z) (P w) ≤ ∫ t in (0 : ℝ)..1, lam X (γ t) * ‖γ' t‖ := by
    unfold hypDist
    refine csInf_le ⟨0, ?_⟩ ⟨γ, γ', hγd, hγc, fun t ht => hQm (hin t ht).1, ?_, ?_, rfl⟩
    · rintro _ ⟨γ, γ', -, -, -, -, -, rfl⟩
      exact intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_nonneg (lam_nonneg _ _) (norm_nonneg _)
    · simp only [hγ, hQ, sub_zero, Complex.ofReal_one, one_mul]
      rw [hζ, mob_neg_mob hw1 hz1]
    · simp [hγ, hQ, mob_zero]
  refine hmain.trans ?_
  clear_value x
  · by_cases hi : IntervalIntegrable (fun t => lam X (γ t) * ‖γ' t‖) volume 0 1
    swap
    · rw [intervalIntegral.integral_undef hi]
      exact Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
    have hcont : ContinuousOn (fun t : ℝ => 2 * x / (1 - ((1 - t) * x) ^ 2)) (Icc 0 1) := by
      have c1 : ContinuousOn (fun t : ℝ => 1 - ((1 - t) * x) ^ 2) (Icc 0 1) := by fun_prop
      exact continuousOn_const.div c1 fun t ht => (hden t ht).ne'
    have hle := intervalIntegral.integral_mono_on zero_le_one hi
      (hcont.intervalIntegrable_of_Icc zero_le_one) fun t ht => by
        have h1 := lam_mul_le hQd hQm (hin t ht).1
        rw [(hin t ht).2] at h1
        calc lam X (γ t) * ‖γ' t‖ = lam X (Q (((1 - t : ℝ) : ℂ) * ζ)) * ‖deriv Q (((1 - t : ℝ) : ℂ) * ζ)‖ * x := by
              simp only [hγ, hγ', norm_mul, norm_neg]; rw [← hxd]; ring
          _ ≤ 2 / (1 - ((1 - t) * x) ^ 2) * x := by gcongr
          _ = _ := by ring
    refine hle.trans (le_of_eq ?_)
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => Real.log (1 - (1 - t) * x) - Real.log (1 + (1 - t) * x))
        (2 * x / (1 - ((1 - t) * x) ^ 2)) t := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have h1 := hden t ht
      have h2 : 0 ≤ (1 - t) * x := mul_nonneg (by linarith [ht.2]) hx0
      have h3 : 0 < 1 - (1 - t) * x := by nlinarith
      have h4 : 0 < 1 + (1 - t) * x := by linarith
      have h5 : HasDerivAt (fun t : ℝ => (1 - t) * x) (-x) t := by
        have := ((hasDerivAt_id' t).const_sub 1).mul_const x; simpa using this
      refine (((h5.const_sub 1).log h3.ne').sub ((h5.const_add 1).log h4.ne')).congr_deriv ?_
      have h6 : 1 - ((1 - t) * x) ^ 2 = (1 - (1 - t) * x) * (1 + (1 - t) * x) := by ring
      rw [h6]
      clear h5 h6 h1
      generalize (1 - t) * x = a at *
      have h7 := h3.ne'
      have h8 := h4.ne'
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]; exact hcont.integrableOn_Icc)]
    rw [Real.log_div (by linarith) (by linarith)]
    simp

/-- The radial integral `∫_D^∞ 2 π sinh l k(l) dl` of Lemma 3.1, in the disk. -/
lemma radial_integral {τ : ℝ} (h0 : 2 / 5 ≤ τ) (h1 : τ < 1) :
    ∫⁻ z in ball (0 : ℂ) 1, (if τ ≤ ‖z‖ then ENNReal.ofReal (Real.log (kk ‖z‖)) else 0) * dsq z ≤
      ENNReal.ofReal (13 * π * (1 - τ ^ 2)) := by
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, (if τ ≤ ‖z‖ then ENNReal.ofReal (Real.log (kk ‖z‖)) else 0) * dsq z ≤
      ((ball (0 : ℂ) τ)ᶜ).indicator (fun _ => ENNReal.ofReal 13) z := fun z hz => by
    by_cases hτ : τ ≤ ‖z‖
    · rw [ite_eq_left hτ, indicator_of_mem (by simpa using hτ), dsq]
      have hz1 := mem_ball_zero_iff.1 hz
      set δ := ‖z‖
      have hδ : 2 / 5 ≤ δ := h0.trans hτ
      have hδ0 : 0 < δ := by linarith
      have hy : -Real.log δ ≤ 1 := by
        rw [neg_le, ← Real.log_exp (-1)]
        refine Real.log_le_log (Real.exp_pos _) (le_trans ?_ hδ)
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.exp_one_gt_d9; norm_num at *; linarith
      have hk := log_kk_le hδ0 hz1 hy
      have hk0 := Real.log_nonneg (one_le_kk hδ0 hz1)
      rw [← ENNReal.ofReal_mul hk0]
      refine ENNReal.ofReal_le_ofReal ?_
      have hy2 : -Real.log δ ≤ (1 - δ) / δ := by
        have := Real.one_sub_inv_le_log_of_pos hδ0
        rw [sub_div, div_self hδ0.ne', one_div]; linarith
      have hy0 := (neg_log_pos hδ0 hz1).le
      have h2 : 0 < 1 - δ ^ 2 := by nlinarith
      calc Real.log (kk δ) * (2 / (1 - δ ^ 2)) ^ 2 ≤ ((1 - δ) / δ) ^ 2 * (2 / (1 - δ ^ 2)) ^ 2 := by
            gcongr; exact hk.trans (by gcongr)
        _ = 4 / (δ * (1 + δ)) ^ 2 := by
            have h3 : 1 - δ ^ 2 = (1 - δ) * (1 + δ) := by ring
            have h4 : 1 - δ ≠ 0 := by linarith
            rw [h3]; field_simp; norm_num
        _ ≤ 13 := by
            rw [div_le_iff₀ (by positivity)]
            have h5 : 14 / 25 ≤ δ * (1 + δ) := by nlinarith
            nlinarith
    · rw [ite_eq_right hτ, zero_mul]; exact zero_le
  refine (setLIntegral_mono' measurableSet_ball hpt).trans ?_
  rw [setLIntegral_indicator measurableSet_ball.compl, setLIntegral_const]
  have hset : (ball (0 : ℂ) τ)ᶜ ∩ ball 0 1 = ball 0 1 \ ball 0 τ := by ext; simp [and_comm]
  rw [hset, measure_sdiff (ball_subset_ball h1.le) measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Complex.volume_ball, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [NNReal.coe_real_pi]; ring

/-- The core of Lemma 3.1, with the distance measured in the universal covering. -/
theorem lemma_3_1_core (hU : Uniformization) (E : Finset ℂ) (hE : (E : Set ℂ).Nontrivial) {v : ℂ} (hv : v ∉ E) {τ : ℝ}
    (h0 : 2 / 5 ≤ τ) (h1 : τ < 1) {S : Set ℂ} (hSE : S ⊆ (E : Set ℂ)ᶜ)
    (hS : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → MapsTo f (ball 0 1) (E : Set ℂ)ᶜ →
      ∀ w ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1, f w = v → f z ∈ S → τ ≤ pd w z) :
    ∫⁻ z in S, ENNReal.ofReal (Real.log (lam (insert v (E : Set ℂ))ᶜ z / lam (E : Set ℂ)ᶜ z)) *
      ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^ 2) ≤ ENNReal.ofReal (13 * π * (1 - τ ^ 2)) := by
  have hEf : (E : Set ℂ).Finite := E.finite_toSet
  set X := (E : Set ℂ)ᶜ with hX
  have hXo : IsOpen X := hEf.isClosed.isOpen_compl
  have hvX : v ∈ X := by simpa [hX] using hv
  have hΩ : (insert v (E : Set ℂ))ᶜ = X \ {v} := by ext; simp [hX, and_comm]
  obtain ⟨e, he⟩ := hE.nonempty
  obtain ⟨pe, hpe⟩ := hU.chart E hEf hE e he
  obtain ⟨P, hP, hP0⟩ := hpe.exists_univ (isPathConnected_compl hEf) (v := v) (by simpa using hv)
  have hs := hP.surj hXo (isPathConnected_compl hEf).isConnected.isPreconnected
  have hΩu : ∀ y ∈ X \ {v}, ∃ f, Univ (X \ {v}) f ∧ f 0 = y := fun y hy => by
    have hE'f := hEf.insert v
    obtain ⟨pe', hpe'⟩ := hU.chart (insert v (E : Set ℂ)) hE'f (hE.mono (subset_insert _ _)) e (mem_insert_of_mem _ he)
    rw [← hΩ] at hy ⊢
    exact hpe'.exists_univ (isPathConnected_compl hE'f) hy
  rw [hΩ]
  classical
  -- a measurable set containing `S`
  set O : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ ∃ w ∈ fib P v, pd w z < τ} with hO
  have hOo : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, w, hw, hwz⟩
    have hc := continuousAt_pd (mem_ball_zero_iff.1 hw.1) (mem_ball_zero_iff.1 hz).le
    filter_upwards [isOpen_ball.mem_nhds hz, hc.eventually_lt_const hwz] with y h1 h2 using ⟨h1, w, hw, h2⟩
  have hPO : IsOpen (P '' O) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have ha := (hP.diff.analyticAt (isOpen_ball.mem_nhds hz.1)).hasStrictDerivAt
    rw [← ha.map_nhds_eq (hP.deriv_ne z hz.1)]
    exact image_mem_map (hOo.mem_nhds hz)
  set A := X \ P '' O with hA
  have hAm : MeasurableSet A := hXo.measurableSet.diff hPO.measurableSet
  have hSA : S ⊆ A := fun x hx => ⟨hSE hx, by
    rintro ⟨z, ⟨hz, w, hw, hwz⟩, rfl⟩
    exact absurd (hS P hP.diff hP.maps w hw.1 z hz hw.2 hx) (not_le.2 hwz)⟩
  refine (lintegral_mono_set hSA).trans ?_
  set k : ℝ → ℝ≥0∞ := fun δ => if τ ≤ δ then ENNReal.ofReal (Real.log (kk δ)) else 0 with hk
  have hkm : Measurable k := by
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    unfold kk; fun_prop
  set H : ℂ → ℝ≥0∞ := A.indicator fun x => ENNReal.ofReal (Real.log (lam (X \ {v}) x / lam X x)) with hH
  have hun := hP.unfold hXo hs hP0 hkm (H := H) fun z hz => by
    by_cases hzA : P z ∈ A
    · rw [hH, indicator_of_mem hzA]
      have hzO : ∀ w ∈ fib P v, τ ≤ pd w z := fun w hw => by
        by_contra hlt
        exact hzA.2 ⟨z, ⟨hz, w, hw, not_le.1 hlt⟩, rfl⟩
      have hzv : P z ≠ v := fun h => by
        have := hzO z ⟨hz, h⟩
        rw [pd, sub_self, norm_zero, zero_div] at this; linarith
      refine (hP.log_ratio_le hXo hΩu hz hzv).trans (le_of_eq ?_)
      congr 1; ext w
      rw [hk]; simp only
      rw [ite_eq_left (hzO w w.2)]
    · rw [hH, indicator_of_notMem hzA]; exact zero_le
  refine le_trans (le_of_eq ?_) (hun.trans (radial_integral h0 h1))
  have h3 : ∀ x, H x * ENNReal.ofReal (lam X x ^ 2) = A.indicator (fun x =>
      ENNReal.ofReal (Real.log (lam (X \ {v}) x / lam X x)) * ENNReal.ofReal (lam X x ^ 2)) x := fun x => by
    by_cases hx : x ∈ A
    · rw [hH, indicator_of_mem hx, indicator_of_mem hx]
    · rw [hH, indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  rw [lintegral_congr h3, setLIntegral_indicator hAm, inter_eq_left.2 sdiff_subset]

/-- **Lemma 3.1.** The constant is absolute: independent of `E`, `#E`, `v` and `D`. The integrand is nonnegative, so
the integral is a Lebesgue integral with values in `[0, ∞]`; `lam (insert v E)ᶜ` is `λ_{X \ {v}}`. The proof replaces
the comparison of Laplacians by a comparison of sums over four points, the exhaustion of a discrete set by finite
sets by an exhaustion of the disk, and computes the last integral in the disk. -/
theorem lemma_3_1 (hU : Uniformization) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ E : Finset ℂ, (E : Set ℂ).Nontrivial → ∀ v ∉ E, ∀ D : ℝ, 1 ≤ D →
      ∫⁻ z in {z | z ∈ (E : Set ℂ)ᶜ ∧ D ≤ hypDist (E : Set ℂ)ᶜ z v},
        ENNReal.ofReal (Real.log (lam (insert v (E : Set ℂ))ᶜ z / lam (E : Set ℂ)ᶜ z) * lam (E : Set ℂ)ᶜ z ^ 2) ≤
      ENNReal.ofReal (C₃ * Real.exp (-D)) := by
  refine ⟨52 * π, by positivity, fun E hE v hv D hD => ?_⟩
  obtain ⟨h0, h1, h2⟩ := th_bounds hD
  have h3 := lemma_3_1_core hU E hE hv h0 h1 (S := {z | z ∈ (E : Set ℂ)ᶜ ∧ D ≤ hypDist (E : Set ℂ)ᶜ z v}) (fun z hz => hz.1)
    fun f hf hm w hw z hz hfw hfz => by
      by_contra hlt
      have h4 := hypDist_le hf hm hw hz
      rw [hfw] at h4
      exact absurd (hfz.2.trans h4) (not_le.2 (log_lt_of_lt_th (pd_nonneg _ _) (not_le.1 hlt)))
  have h5 : ENNReal.ofReal (13 * π * (1 - th D ^ 2)) ≤ ENNReal.ofReal (52 * π * Real.exp (-D)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.pi_pos; nlinarith
  refine le_trans (le_of_eq ?_) (h3.trans h5)
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul' (sq_nonneg _)]

end PartQ

section PartR

open Set Filter Topology Metric MeasureTheory
open scoped Real ComplexConjugate ENNReal

variable {E E' : Set ℂ} {e : ℂ} {p q : ℂ → ℂ}

/-! ## 19. Proposition 3.2 and Lemma 3.3 -/

/-- `v` is not in the `a`-part of the cusps of `ℂ \ E` at the points of `S`. -/
def UnseenAt (E S : Set ℂ) (v : ℂ) (a : ℝ) : Prop :=
  ∀ e ∈ S, ∀ p, CuspChart E e p → ∀ t ∈ ball (0 : ℂ) a, p t ≠ v

/-- `v_n` is **unseen** from `S_n ⊆ E_n`: for every `a < 1`, eventually `v_n ∉ π_e(D(0, a))` for all `e ∈ S_n`. (Every
chart is allowed; they differ by rotations of the disk.) -/
def Unseen (E S : ℕ → Set ℂ) (v : ℕ → ℂ) : Prop := ∀ a < 1, ∀ᶠ n in atTop, UnseenAt (E n) (S n) (v n) a

lemma UnseenAt.mono {E S : Set ℂ} {v : ℂ} {a b : ℝ} (h : UnseenAt E S v b) (hab : a ≤ b) : UnseenAt E S v a :=
  fun e he p hp t ht => h e he p hp t (ball_subset_ball hab ht)

/-- If `v` is not seen in the `a`-part of the cusp, its cost is at most `log (1 / a)`. -/
lemma cost_le_of_unseen (hU : Uniformization) (hE : E.Finite) (hEn : E.Nontrivial) (he : e ∈ E) {v : ℂ} {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hv : UnseenAt E {e} v a) : cost E (insert v E) e ≤ Real.log (1 / a) := by
  obtain ⟨p, h⟩ := hU.chart E hE hEn e he
  have he' : e ∈ insert v E := mem_insert_of_mem _ he
  obtain ⟨q, h'⟩ := hU.chart (insert v E) (hE.insert v) (hEn.mono (subset_insert _ _)) e he'
  have hm : ∀ t ∈ ball (0 : ℂ) 1, (a : ℂ) * t ∈ ball (0 : ℂ) a := fun t ht => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    have := mem_ball_zero_iff.1 ht; nlinarith
  have hsub : ball (0 : ℂ) a ⊆ ball 0 1 := ball_subset_ball ha1.le
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  obtain ⟨F, -, -, -, -, -, -, h7, h8⟩ := h'.compare he' (f := fun t => p (a * t))
    (h.diff.comp (by fun_prop) fun t ht => hsub (hm t ht)) (by simp [h.zero]) fun t ht ht0 => by
      rintro (h1 | h1)
      · exact hv e rfl p h _ (hm t ht) h1
      · exact h.maps _ (hsub (hm t ht)) (mul_ne_zero hac ht0) h1
  have hd : deriv (fun t => p (a * t)) 0 = deriv p 0 * a := by
    have h1 : HasDerivAt p (deriv p 0) ((a : ℂ) * 0) := by rw [mul_zero]; exact h.hasDerivAt
    have h2 := HasDerivAt.comp (h₂ := p) 0 h1 ((hasDerivAt_id' (0 : ℂ)).const_mul (a : ℂ))
    rw [Function.comp_def] at h2
    rw [h2.deriv, mul_one]
  rw [hd] at h8
  have h9 := congrArg norm h8
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le] at h9
  have p1 := norm_pos_iff.2 h.deriv_ne
  have p2 := norm_pos_iff.2 h'.deriv_ne
  rw [cost, h.rad_eq he, h'.rad_eq he']
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_div_iff₀ p2 ha0, h9, one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) h7

lemma pd_far {α : ℝ} (h0 : 0 ≤ α) {x y : ℂ} (hx : α ≤ ‖x‖) (hx1 : ‖x‖ < 1) (hy : ‖y‖ < 1 / 8) :
    1 - pd x y ^ 2 ≤ 2 * (1 - α ^ 2) := by
  have h1 := one_sub_mob (a := -x) (z := y) (by simpa using hx1) (by linarith)
  rw [← pd_eq, norm_neg, map_neg, neg_mul, ← sub_eq_add_neg] at h1
  have h2 : 7 / 8 ≤ ‖1 - conj x * y‖ := by
    have := norm_sub_norm_le (1 : ℂ) (conj x * y)
    rw [norm_one, norm_mul, Complex.norm_conj] at this
    nlinarith [norm_nonneg x, norm_nonneg y]
  rw [h1, div_le_iff₀ (by positivity)]
  have h3 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h4 : 1 - ‖x‖ ^ 2 ≤ 1 - α ^ 2 := by nlinarith
  have h5 : 1 / 2 ≤ ‖1 - conj x * y‖ ^ 2 := by nlinarith
  calc (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) ≤ (1 - α ^ 2) * 1 := by
        gcongr <;> nlinarith [norm_nonneg y]
    _ ≤ 2 * (1 - α ^ 2) * ‖1 - conj x * y‖ ^ 2 := by nlinarith

/-- **Proposition 3.2, quantitative form.** The number `a` depends on `η` only: not on `E`, `S`, `#S` or `v`. -/
theorem prop_3_2_quant (hU : Uniformization) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ E S : Finset ℂ, (E : Set ℂ).Nontrivial → S ⊆ E → ∀ v ∉ E, UnseenAt E S v a →
      ∑ e ∈ S, cost E (insert v (E : Set ℂ)) e ≤ η := by
  obtain ⟨Y, hY⟩ := exists_goodY hU
  have hb := bandArea_pos hY.pos
  have hb' : 0 < (bandArea Y).toReal := ENNReal.toReal_pos hb.1.ne' hb.2
  have hY0 := hY.pos
  set c := 1 / (16 * (8 * Y + 2)) with hc
  have hc0 : 0 < c := by positivity
  set b := (bandArea Y).toReal with hbd
  -- the radii
  set s := min (1 / 4) (c * b * η / (13 * π)) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 / 4 := min_le_left _ _
  have hs2 : 13 * π * s ≤ c * b * η := by
    have := min_le_right (1 / 4) (c * b * η / (13 * π))
    rw [← hs, le_div_iff₀ (by positivity)] at this; linarith
  set τ := √(1 - s) with hτ
  have hτ2 : τ ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  have hτ1 : τ < 1 := by nlinarith
  have hτ3 : 2 / 5 ≤ τ := by nlinarith
  set a := √(1 - s / 2) with ha
  have ha2 : a ^ 2 = 1 - s / 2 := Real.sq_sqrt (by linarith)
  have ha00 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a < 1 := by nlinarith
  have ha3 : 1 / 2 ≤ a := by nlinarith
  have ha0 : 0 < a := by linarith
  refine ⟨a, ha0, ha1, fun E S hE hSE v hv hun => ?_⟩
  have hEf : (E : Set ℂ).Finite := E.finite_toSet
  set E' : Set ℂ := insert v (E : Set ℂ) with hE'
  have hEf' : E'.Finite := hEf.insert v
  have hEE : (E : Set ℂ) ⊆ E' := subset_insert _ _
  have hEn' := hE.mono hEE
  have hp : ∀ e ∈ S, ∃ p, CuspChart E e p := fun e he => hU.chart E hEf hE e (hSE he)
  have hq : ∀ e ∈ S, ∃ q, CuspChart E' e q := fun e he => hU.chart E' hEf' hEn' e (hEE (hSE he))
  choose! p hp using hp
  choose! q hq using hq
  have hκ : ∀ e ∈ S, 0 ≤ cost E E' e := fun e he => cost_nonneg hU hEf hE hEf' hEE (hSE he)
  have hκ1 : ∀ e ∈ S, cost E E' e ≤ 1 := fun e he => by
    refine (cost_le_of_unseen hU hEf hE (hSE he) ha0 ha1 fun x hx => ?_).trans ?_
    · rw [mem_singleton_iff.1 hx]; exact hun e he
    · refine (Real.log_le_log (by positivity) ?_).trans_eq (Real.log_exp 1)
      rw [div_le_iff₀ ha0]
      have := Real.exp_one_gt_d9; norm_num at this; nlinarith
  have hinj : ∀ e ∈ S, InjOn (q e) (band Y) := fun e he =>
    ((hq e he).lemma_2_1_b hU hEf' hEn' (hEE (hSE he))).1.mono (band_subset hY)
  set A : ℂ → Set ℂ := fun e => q e '' band Y with hA
  have hAm : ∀ e ∈ S, MeasurableSet (A e) := fun e he => measurableSet_image_holo (isOpen_band Y).measurableSet
    (fun z hz => ((hq e he).analyticAt (hY.sub_one hz)).differentiableAt) (hinj e he)
  have hAd : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint (A e₁) (A e₂) := fun e₁ h₁ e₂ h₂ hne =>
    (lemma_2_1_b_disjoint hU hEf' hEn' (hEE (hSE h₁)) (hEE (hSE h₂)) hne (hq _ h₁) (hq _ h₂)).mono
      (image_mono (band_subset hY)) (image_mono (band_subset hY))
  have hAsub : ∀ e ∈ S, A e ⊆ E'ᶜ := fun e he => by
    rintro _ ⟨t, ht, rfl⟩; exact (hq e he).maps t (hY.sub_one ht) (band_mem ht).2.1
  -- the bands are far from `v`
  have hfar := lemma_3_1_core hU E hE hv hτ3 hτ1 (S := ⋃ e ∈ S, A e)
    (iUnion₂_subset fun e he => (hAsub e he).trans (compl_subset_compl.2 hEE)) (by
      intro f hf hm w hw z hz hfw hfz
      obtain ⟨e, he, t, ht, hqt⟩ := mem_iUnion₂.1 hfz
      have ht1 := hY.sub_one ht
      obtain ⟨F, -, h2, h3, h4, -, h6, -, -⟩ := (hp e he).compare (hSE he) (hq e he).diff (hq e he).zero
        fun x hx hne hm => (hq e he).maps x hx hne (hEE hm)
      have hFt := h6 t ht1
      obtain ⟨g, g1, g2, g3, g4⟩ := (hp e he).cov.lift isOpen_ball (convex_ball (0 : ℂ) 1) hf hm hz
        (b := F t) ⟨h2 ht1, h3 t ht1 (band_mem ht).2.1⟩ (by rw [h4 t ht1, hqt])
      have h7 := pd_le g1 (fun x hx => (g2 hx).1) hw hz
      rw [g4] at h7
      have h8 : a ≤ ‖g w‖ := by
        by_contra hlt
        exact hun e he (p e) (hp e he) (g w) (mem_ball_zero_iff.2 (not_le.1 hlt)) (by rw [g3 w hw, hfw])
      have h9 := pd_far ha00 h8 (mem_ball_zero_iff.1 (g2 hw).1) (hFt.trans_lt (ht.2.trans hY.lt))
      have h10 : τ ^ 2 ≤ pd (g w) (F t) ^ 2 := by rw [hτ2]; rw [ha2] at h9; linarith
      exact ((pow_le_pow_iff_left₀ hτ0 (pd_nonneg _ _) two_ne_zero).1 h10).trans h7)
  -- lower bound for the integral over a band
  have hlow : ∀ e ∈ S, ENNReal.ofReal (c * cost E E' e) * bandArea Y ≤ ∫⁻ z in A e,
      ENNReal.ofReal (Real.log (lam E'ᶜ z / lam (E : Set ℂ)ᶜ z)) * ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^ 2) := fun e he => by
    refine le_trans (mul_le_mul_right (bandArea_le (hq e he) hEf'.isClosed hY (hinj e he)) _) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (hAm e he) ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨ρ, h0, h1, h2, h3⟩ := band_ratio (hp e he) (hq e he) hEf.isClosed hEf'.isClosed hEE (hSE he) (hκ e he) hY ht
    have h4 := h3 (hκ1 e he)
    rw [min_eq_right (hκ1 e he)] at h2
    have hl := (hq e he).lam_mul hEf'.isClosed (hY.sub_one ht) (band_mem ht).2.1
    have hl0 : 0 < lam E'ᶜ (q e t) := by
      refine lt_of_le_of_ne (lam_nonneg _ _) fun h => ?_
      rw [← h, zero_mul] at hl
      have h5 := (band_mem ht).1; have h6 := (band_mem ht).2.2.1
      have : 0 < 1 / (‖t‖ * -Real.log ‖t‖) := by
        have : 0 < -Real.log ‖t‖ := by linarith
        positivity
      linarith
    have hρ : 0 < ρ := by linarith
    have hlog : cost E E' e / (8 * Y + 2) ≤ Real.log (lam E'ᶜ (q e t) / lam (E : Set ℂ)ᶜ (q e t)) := by
      rw [h1, show lam E'ᶜ (q e t) / (ρ * lam E'ᶜ (q e t)) = ρ⁻¹ by field_simp, Real.log_inv]
      have := Real.log_le_sub_one_of_pos hρ; linarith
    have hκe := hκ e he
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (le_trans (by positivity) hlog)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc c * cost E E' e * lam E'ᶜ (q e t) ^ 2 =
          cost E E' e / (8 * Y + 2) * ((1 / 4 * lam E'ᶜ (q e t)) ^ 2) := by rw [hc]; field_simp; ring
      _ ≤ _ := by
        rw [h1] at hlog ⊢
        have h5 : 1 / 4 * lam E'ᶜ (q e t) ≤ ρ * lam E'ᶜ (q e t) := by gcongr
        have h6 : 0 ≤ cost E E' e / (8 * Y + 2) := by positivity
        exact mul_le_mul hlog (by gcongr) (by positivity) (h6.trans hlog)
  rw [lintegral_biUnion_finset (fun e he e' he' hne => hAd e he e' he' hne) hAm] at hfar
  have h1 := (Finset.sum_le_sum hlow).trans hfar
  have h2 : ∀ e ∈ S, ENNReal.ofReal (c * cost E E' e) * bandArea Y = ENNReal.ofReal (c * cost E E' e * b) := fun e he => by
    rw [ENNReal.ofReal_mul (mul_nonneg hc0.le (hκ e he)), hbd, ENNReal.ofReal_toReal hb.2]
  rw [Finset.sum_congr rfl h2, ← ENNReal.ofReal_sum_of_nonneg fun e he =>
    mul_nonneg (mul_nonneg hc0.le (hκ e he)) hb'.le, ENNReal.ofReal_le_ofReal_iff (by
      rw [hτ2]; have := Real.pi_pos; nlinarith), hτ2] at h1
  have h3 : ∑ e ∈ S, c * cost E E' e * b = c * b * ∑ e ∈ S, cost E E' e := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  rw [h3] at h1
  have h4 : c * b * ∑ e ∈ S, cost E E' e ≤ c * b * η := by linarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- **Proposition 3.2.** -/
theorem prop_3_2 (hU : Uniformization) {E S : ℕ → Finset ℂ} {v : ℕ → ℂ} (hE : ∀ n, (E n : Set ℂ).Nontrivial)
    (hS : ∀ n, S n ⊆ E n) (hv : ∀ n, v n ∉ E n) (hun : Unseen (fun n => E n) (fun n => S n) v) :
    Tendsto (fun n => ∑ e ∈ S n, cost (E n) (insert (v n) (E n : Set ℂ)) e) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro η hη
  obtain ⟨a, -, ha1, h⟩ := prop_3_2_quant hU (half_pos hη)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hun a ha1)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := h (E n) (S n) (hE n) (hS n) (v n) (hv n) (hN n hn.le)
  have h2 : 0 ≤ ∑ e ∈ S n, cost (E n) (insert (v n) (E n : Set ℂ)) e := Finset.sum_nonneg fun e he =>
    cost_nonneg hU (E n).finite_toSet (hE n) ((E n).finite_toSet.insert _) (subset_insert _ _) (hS n he)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]; linarith

/-- **Lemma 3.3.** The hypothesis is stated as `dist(v, E \ S) ≤ ε dist(v, S)` eventually, for every `ε > 0`, with
`dist` read through its witnesses: there is `x ∈ E \ S` with `|v - x| ≤ ε |v - e|` for all `e ∈ S`. For finite sets with
`E \ S` nonempty this is the paper's hypothesis. -/
theorem lemma_3_3 (hU : Uniformization) {E S : ℕ → Set ℂ} {v : ℕ → ℂ} (hEf : ∀ n, (E n).Finite)
    (hE : ∀ n, (E n).Nontrivial) (hS : ∀ n, S n ⊆ E n)
    (hd : ∀ ε > 0, ∀ᶠ n in atTop, ∃ x ∈ E n \ S n, ∀ e ∈ S n, ‖v n - x‖ ≤ ε * ‖v n - e‖) : Unseen E S v := by
  intro a ha
  obtain ⟨C, c, hC, hc, h⟩ := lemma_2_3 hU (a := max a (1 / 2)) (by positivity) (max_lt ha (by norm_num))
  filter_upwards [hd (c / (2 * C)) (by positivity)] with n hn e he p hp t ht hpt
  obtain ⟨x, hx, hxe⟩ := hn
  have hne : x ≠ e := fun h => hx.2 (h ▸ he)
  obtain ⟨h1, h2⟩ := h (E n) (hEf n) (hE n) e (hS n he) p hp t ((mem_ball_zero_iff.1 ht).le.trans (le_max_left _ _))
  have h3 := h2 x hx.1 hne
  have h4 := hxe e he
  rw [hpt] at h1 h3
  have h5 := spacing_pos (hEf n) (hE n) e
  have h6 := spacing_le hx.1 hne
  have h7 : c / (2 * C) * ‖v n - e‖ ≤ c / 2 * spacing (E n) e := by
    calc _ ≤ c / (2 * C) * (C * spacing (E n) e) := by gcongr
      _ = _ := by field_simp
  have h8 : c * spacing (E n) e ≤ c * ‖e - x‖ := by
    gcongr
    rw [norm_sub_rev]; exact h6
  nlinarith [mul_pos hc h5]

end PartR


end GeneralMultibrot.UnboundedCuspTheory
