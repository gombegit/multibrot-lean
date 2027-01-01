/-
Private GeneralMultibrot research development.
Port of Kurik MLC/Koebe.lean's exact growth/distortion derivation,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
Proof uses already checked area/Bieberbach second coefficient.
-/
module
public import GeneralMultibrot.KoebeQuarter
public import GeneralMultibrot.UnboundedFiniteOrbitArea
public import GeneralMultibrot.CanonicalGaussStokes

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedKoebeGrowth
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal
/-- The invariant form of Bieberbach's theorem. -/
theorem pre_schwarzian {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    {a : ℂ} (ha : ‖a‖ < 1) :
    ‖(1 - ‖a‖ ^ 2 : ℝ) * (deriv (deriv f) a / deriv f a) - 2 * conj a‖ ≤ 4 := by
  have hs : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 + conj a * z ≠ 0 := by
    intro z hz h
    rw [mem_ball_zero_iff] at hz
    have : ‖conj a * z‖ = 1 := by
      rw [← neg_eq_of_add_eq_zero_right h, norm_neg, norm_one]
    rw [norm_mul, RCLike.norm_conj] at this
    nlinarith [norm_nonneg a, norm_nonneg z]
  let T : ℂ → ℂ := fun z => (z + a) / (1 + conj a * z)
  have hTd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt T ((1 - ‖a‖ ^ 2 : ℝ) / (1 + conj a * z) ^ 2) z := by
    intro z hz
    have h1 := ((hasDerivAt_id' z).add_const a).fun_div
      (((hasDerivAt_id' z).const_mul (conj a)).const_add 1) (hden z hz)
    convert h1 using 1
    have : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - a * conj a := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [this]; ring
  have hTm : ∀ z ∈ ball (0 : ℂ) 1, T z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    have hz' := mem_ball_zero_iff.1 hz
    rw [mem_ball_zero_iff]
    simp only [T]
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hden z hz)), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have e : ‖1 + conj a * z‖ ^ 2 - ‖z + a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
      ring
    have : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := mul_pos hs (by nlinarith [norm_nonneg z])
    linarith
  have hTi : InjOn T (ball 0 1) := by
    intro z hz w hw h
    simp only [T] at h
    rw [div_eq_div_iff (hden z hz) (hden w hw)] at h
    have h2 : (z - w) * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 0 := by
      have : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - a * conj a := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [this]; linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (by exact_mod_cast hs.ne'))
  have hT0 : T 0 = a := by simp [T]
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h01 : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  have ha' : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha
  have hFd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (f ∘ T)
      (deriv f (T z) * ((1 - ‖a‖ ^ 2 : ℝ) / (1 + conj a * z) ^ 2)) z := fun z hz =>
    ((hf.differentiableAt (isOpen_ball.mem_nhds (hTm z hz))).hasDerivAt).comp z (hTd z hz)
  have hB := KoebeQuarter.second_coeff (f := f ∘ T) (fun z hz => (hFd z hz).differentiableAt.differentiableWithinAt)
    (hinj.comp hTi hTm)
  have hF' : deriv (f ∘ T) =ᶠ[𝓝 0]
      fun z => deriv f (T z) * ((1 - ‖a‖ ^ 2 : ℝ) / (1 + conj a * z) ^ 2) := by
    filter_upwards [h01] with z hz using (hFd z hz).deriv
  have hF1 : deriv (f ∘ T) 0 = deriv f a * (1 - ‖a‖ ^ 2 : ℝ) := by
    rw [(hFd 0 h00).deriv, hT0]; simp
  have hF2 : deriv (deriv (f ∘ T)) 0 = (1 - ‖a‖ ^ 2 : ℝ) *
      ((1 - ‖a‖ ^ 2 : ℝ) * deriv (deriv f) a - 2 * conj a * deriv f a) := by
    rw [hF'.deriv_eq]
    have hfa : HasDerivAt (deriv f) (deriv (deriv f) a) (T 0) := by
      rw [hT0]; exact ((hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds ha')).hasDerivAt
    have h1 := hfa.comp 0 (hTd 0 h00)
    have h2 := (hasDerivAt_const (0 : ℂ) ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)).fun_div
      ((((hasDerivAt_id' (0 : ℂ)).const_mul (conj a)).const_add 1).fun_pow 2) (by simp)
    have h3 := h1.fun_mul h2
    simp only [Function.comp_apply] at h3
    rw [h3.deriv, hT0]; simp; ring
  rw [hF1, hF2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at hB
  have hfa0 := ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hf hinj ha'
  have hfp : 0 < ‖deriv f a‖ := norm_pos_iff.2 hfa0
  have e : (1 - ‖a‖ ^ 2 : ℝ) * (deriv (deriv f) a / deriv f a) - 2 * conj a
      = ((1 - ‖a‖ ^ 2 : ℝ) * deriv (deriv f) a - 2 * conj a * deriv f a) / deriv f a := by
    field_simp
  rw [e, norm_div, div_le_iff₀ hfp]
  refine le_of_mul_le_mul_left ?_ hs
  linarith

/-- **Koebe distortion theorem.** -/
theorem distortion {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖deriv f z‖ ≤ ‖deriv f 0‖ * (1 + ‖z‖) / (1 - ‖z‖) ^ 3 ∧
      ‖deriv f 0‖ * (1 - ‖z‖) / (1 + ‖z‖) ^ 3 ≤ ‖deriv f z‖ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf'd := hf.deriv isOpen_ball
  have hne := fun w (hw : w ∈ ball (0 : ℂ) 1) => ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hf hinj hw
  obtain ⟨l, hl0, hl, hle⟩ := KoebeQuarter.exists_log hf'd hne
  set r := ‖z‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hz0
  set e : ℂ := z / r with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact div_self hr0.ne'
  have hze : (r : ℂ) * e = z := by
    rw [he]; field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast hr0.ne']
  have hmem : ∀ t ∈ Icc (0 : ℝ) r, (t : ℂ) * e ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff, norm_mul, he1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hz
  -- derivative of `Re l` along the radius
  let u : ℝ → ℝ := fun t => (l (t * e)).re
  let d : ℝ → ℝ := fun t => (deriv (deriv f) (t * e) / deriv f (t * e) * e).re
  have hu : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt u (d t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * e) e t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const e
    have h2 := (hl _ (hmem t ht)).comp t h1
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2)
  have hd : ∀ t ∈ Icc (0 : ℝ) r, |(1 - t ^ 2) * d t - 2 * t| ≤ 4 := by
    intro t ht
    have h1 := pre_schwarzian hf hinj (mem_ball_zero_iff.1 (hmem t ht))
    have h2 : ‖(t : ℂ) * e‖ = t := by
      rw [norm_mul, he1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
    rw [h2] at h1
    have h3 : (1 - t ^ 2) * d t - 2 * t = (((1 - t ^ 2 : ℝ) *
        (deriv (deriv f) (t * e) / deriv f (t * e)) - 2 * conj ((t : ℂ) * e)) * e).re := by
      have h4 : conj ((t : ℂ) * e) * e = (t : ℂ) := by
        rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (conj e), Complex.mul_conj,
          Complex.normSq_eq_norm_sq, he1]; simp
      have h5 : ((1 - t ^ 2 : ℝ) * (deriv (deriv f) (t * e) / deriv f (t * e)) - 2 * conj ((t : ℂ) * e)) * e
          = (1 - t ^ 2 : ℝ) * (deriv (deriv f) (t * e) / deriv f (t * e) * e) - ((2 * t : ℝ) : ℂ) := by
        push_cast; linear_combination (-2) * h4
      rw [h5, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [h3]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, he1, mul_one]; exact h1
  have hr01 : ∀ t ∈ Icc (0 : ℝ) r, 0 < 1 - t ∧ 0 < 1 + t := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hexp : ‖deriv f z‖ = ‖deriv f 0‖ * Real.exp (u r) := by
    have := hle z (mem_ball_zero_iff.2 hz)
    have h5 : ‖Complex.exp (l z)‖ = ‖deriv f z / deriv f 0‖ := by rw [this]
    rw [Complex.norm_exp, norm_div] at h5
    simp only [u]; rw [hze, h5]
    field_simp [norm_ne_zero_iff.2 (hne 0 h00)]
  have hu0 : u 0 = 0 := by simp [u, hl0]
  have hrm : r ∈ Icc (0 : ℝ) r := ⟨hr0.le, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) r := ⟨le_rfl, hr0.le⟩
  have hfp : 0 ≤ ‖deriv f 0‖ := norm_nonneg _
  constructor
  · -- `log (1+t) - 3 log (1-t) - u` is monotone
    have hmono : MonotoneOn (fun t => Real.log (1 + t) - 3 * Real.log (1 - t) - u t) (Icc 0 r) := by
      have hD : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt
          (fun t => Real.log (1 + t) - 3 * Real.log (1 - t) - u t)
          (1 / (1 + t) - 3 * (-1 / (1 - t)) - d t) t := fun t ht =>
        ((((hasDerivAt_id' t).const_add 1).log (hr01 t ht).2.ne').fun_sub
          ((((hasDerivAt_id' t).const_sub 1).log (hr01 t ht).1.ne').const_mul 3)).fun_sub (hu t ht)
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
      have ht' := interior_subset ht
      rw [(hD t ht').deriv]
      obtain ⟨h1, h2⟩ := hr01 t ht'
      have h3 := (abs_le.1 (hd t ht')).2
      have : 1 / (1 + t) - 3 * (-1 / (1 - t)) - d t
          = (4 + 2 * t - (1 - t ^ 2) * d t) / ((1 + t) * (1 - t)) := by field_simp; ring
      rw [this]; exact div_nonneg (by linarith) (by positivity)
    have h6 := hmono h0m hrm hr0.le
    simp only [add_zero, sub_zero, Real.log_one, mul_zero, hu0] at h6
    obtain ⟨h1, h2⟩ := hr01 r hrm
    rw [hexp, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hfp
    rw [← Real.exp_log h2, ← Real.exp_log (pow_pos h1 3), ← Real.exp_sub, Real.log_pow]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  · have hmono : MonotoneOn (fun t => u t - (Real.log (1 - t) - 3 * Real.log (1 + t))) (Icc 0 r) := by
      have hD : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt
          (fun t => u t - (Real.log (1 - t) - 3 * Real.log (1 + t)))
          (d t - (-1 / (1 - t) - 3 * (1 / (1 + t)))) t := fun t ht =>
        (hu t ht).fun_sub ((((hasDerivAt_id' t).const_sub 1).log (hr01 t ht).1.ne').fun_sub
          ((((hasDerivAt_id' t).const_add 1).log (hr01 t ht).2.ne').const_mul 3))
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
      have ht' := interior_subset ht
      rw [(hD t ht').deriv]
      obtain ⟨h1, h2⟩ := hr01 t ht'
      have h3 := (abs_le.1 (hd t ht')).1
      have : d t - (-1 / (1 - t) - 3 * (1 / (1 + t)))
          = ((1 - t ^ 2) * d t + 4 - 2 * t) / ((1 + t) * (1 - t)) := by field_simp; ring
      rw [this]; exact div_nonneg (by linarith) (by positivity)
    have h6 := hmono h0m hrm hr0.le
    simp only [add_zero, sub_zero, Real.log_one, mul_zero, hu0] at h6
    obtain ⟨h1, h2⟩ := hr01 r hrm
    rw [hexp, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hfp
    rw [← Real.exp_log h1, ← Real.exp_log (pow_pos h2 3), ← Real.exp_sub, Real.log_pow]
    exact Real.exp_le_exp.2 (by push_cast; linarith)

/-- **Koebe growth theorem**, upper bound. -/
theorem growth {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    {z : ℂ} (hz : ‖z‖ < 1) : ‖f z - f 0‖ ≤ ‖deriv f 0‖ * ‖z‖ / (1 - ‖z‖) ^ 2 := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [norm_nonneg z, ht.2]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (s * z) - f 0) (deriv f (t * z) * z) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    exact ((hf.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt.comp t h1).sub_const _
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * ‖z‖ := fun t ht => by
    nlinarith [norm_nonneg z, ht.2, ht.1]
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => ‖deriv f 0‖ * (s * ‖z‖) / (1 - s * ‖z‖) ^ 2)
      (‖deriv f 0‖ * (1 + t * ‖z‖) / (1 - t * ‖z‖) ^ 3 * ‖z‖) t := by
    intro t ht
    have hp := (hpos t ht).ne'
    have h1 := (((hasDerivAt_id' t).mul_const ‖z‖).const_mul ‖deriv f 0‖).fun_div
      ((((hasDerivAt_id' t).mul_const ‖z‖).const_sub 1).fun_pow 2) (pow_ne_zero 2 hp)
    convert h1 using 1
    field_simp; ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := (0 : ℝ)) (b := 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (B := fun s : ℝ => ‖deriv f 0‖ * (s * ‖z‖) / (1 - s * ‖z‖) ^ 2) (by simp)
    (fun t ht => (hB t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun t ht => ?_)
    (right_mem_Icc.2 zero_le_one)
  · simpa using h
  · have ht' := Ico_subset_Icc_self ht
    have h1 := (distortion hf hinj (mem_ball_zero_iff.1 (hmem t ht'))).1
    have h2 : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht'.1]
    rw [h2] at h1
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

end GeneralMultibrot.UnboundedKoebeGrowth
