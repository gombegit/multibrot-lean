/-
Private general-degree Multibrot.
Kurik mandelbrot-mlc 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/Cusps.lean only the dynamic-free disk automorphism and hyperbolic
density formulas, Apache-2.0. Actual local isometry from the lifted
universal cover property, no cusp existence or preprint assumption.
-/
module
public import GeneralMultibrot.CanonicalAF
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate

noncomputable section
namespace GeneralMultibrot.CanonicalHyperbolic

lemma h00 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos

/-- The automorphism of the unit disk that maps `0` to `a`. -/
noncomputable def mob (a z : ℂ) : ℂ := (z + a) / (1 + conj a * z)

lemma mob_den {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 + conj a * z ≠ 0 := by
  intro h
  have h1 : ‖conj a * z‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_right h]; simp
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

lemma mob_id (a z : ℂ) : ‖1 + conj a * z‖ ^ 2 - ‖z + a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

lemma norm_mob_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by
  rw [mob, norm_div, div_lt_one (norm_pos_iff.2 (mob_den ha hz))]
  have h := mob_id a z
  have h1 : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

lemma mob_zero (a : ℂ) : mob a 0 = a := by simp [mob]

lemma mapsTo_mob {a : ℂ} (ha : ‖a‖ < 1) : MapsTo (mob a) (ball 0 1) (ball 0 1) := fun z hz => by
  rw [mem_ball_zero_iff] at hz ⊢; exact norm_mob_lt ha hz

lemma differentiableOn_mob {a : ℂ} (ha : ‖a‖ < 1) : DifferentiableOn ℂ (mob a) (ball 0 1) := by
  intro z hz
  have := mob_den ha (mem_ball_zero_iff.1 hz)
  exact DifferentiableAt.differentiableWithinAt (by unfold mob; fun_prop (disch := assumption))

lemma hasDerivAt_mob (a : ℂ) : HasDerivAt (mob a) ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) 0 := by
  have h := ((hasDerivAt_id' (0 : ℂ)).add_const a).fun_div
    (((hasDerivAt_id' (0 : ℂ)).const_mul (conj a)).const_add 1) (by simp)
  refine h.congr_deriv ?_
  have := Complex.mul_conj' a
  simp [this]

lemma mob_neg_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob a (mob (-a) z) = z := by
  have h1 := mob_den (a := -a) (by simpa using ha) hz
  have h2 := mob_den ha (norm_mob_lt (a := -a) (by simpa using ha) hz)
  have h3 : mob (-a) z * (1 + conj (-a) * z) = z + -a := div_mul_cancel₀ _ h1
  rw [mob, div_eq_iff h2]
  apply mul_right_cancel₀ h1
  simp only [map_neg] at h3 ⊢
  linear_combination (1 - conj a * z) * h3

/-- Schwarz–Pick, infinitesimal. -/
lemma norm_deriv_le_pick {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hm : MapsTo F (ball 0 1) (ball 0 1)) :
    ‖deriv F 0‖ ≤ 1 - ‖F 0‖ ^ 2 := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hF0 := mem_ball_zero_iff.1 (hm h00)
  have hnF : ‖-F 0‖ < 1 := by simpa using hF0
  have hpos : 0 < 1 - ‖F 0‖ ^ 2 := by nlinarith [norm_nonneg (F 0)]
  have h1 : DifferentiableOn ℂ (fun z => mob (-F 0) (F z)) (ball 0 1) := (differentiableOn_mob hnF).comp hF hm
  have h2 := Complex.norm_deriv_le_one_of_mapsTo_ball h1
    (((mapsTo_mob hnF).comp hm).mono_right (by simp [mob]; exact ball_subset_closedBall)) one_pos
  have h3 : HasDerivAt (mob (-F 0)) (1 - ‖F 0‖ ^ 2 : ℝ)⁻¹ (F 0) := by
    have hd : 1 + conj (-F 0) * F 0 = ((1 - ‖F 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_neg, neg_mul, Complex.conj_mul']; push_cast; ring
    have hd0 : ((1 - ‖F 0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have h := ((hasDerivAt_id' (F 0)).add_const (-F 0)).fun_div
      (((hasDerivAt_id' (F 0)).const_mul (conj (-F 0))).const_add 1) (by rw [hd]; exact hd0)
    refine h.congr_deriv ?_
    rw [hd]; field_simp; simp
  have h4 := (h3.comp 0 (hF.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt).deriv
  change deriv (fun z => mob (-F 0) (F z)) 0 = _ at h4
  rw [h4, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_one] at h2
  exact h2

/-- The density `λ_X` of the hyperbolic metric (curvature `-1`), defined as the smallest `2 / |f' 0|` over the
holomorphic maps `f` of the unit disk to `X` with `f 0 = z`. For `X = ℂ \ E` it is the density for which the
charts are local isometries: `CuspChart.lam_mul`. -/
noncomputable def lam (X : Set ℂ) (z : ℂ) : ℝ :=
  sInf {l | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) X ∧ f 0 = z ∧ deriv f 0 ≠ 0 ∧
    l = 2 / ‖deriv f 0‖}

structure Univ (X : Set ℂ) (p : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ p (ball 0 1)
  maps : MapsTo p (ball 0 1) X
  deriv_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv p z ≠ 0
  lift : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → MapsTo f (ball 0 1) X → ∀ a ∈ ball (0 : ℂ) 1,
    ∀ b ∈ ball (0 : ℂ) 1, p b = f a → ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
      MapsTo F (ball 0 1) (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, p (F z) = f z) ∧ F a = b

lemma lam_nonneg (X : Set ℂ) (z : ℂ) : 0 ≤ lam X z :=
  Real.sInf_nonneg (by rintro _ ⟨f, -, -, -, -, rfl⟩; positivity)

lemma lam_bdd (X : Set ℂ) (z : ℂ) : BddBelow {l | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
    MapsTo f (ball 0 1) X ∧ f 0 = z ∧ deriv f 0 ≠ 0 ∧ l = 2 / ‖deriv f 0‖} :=
  ⟨0, by rintro _ ⟨f, -, -, -, -, rfl⟩; positivity⟩

/-- Schwarz–Pick for `lam`: holomorphic maps of the disk do not increase the metric. -/
lemma lam_mul_le {X : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hm : MapsTo f (ball 0 1) X)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) : lam X (f t) * ‖deriv f t‖ ≤ 2 / (1 - ‖t‖ ^ 2) := by
  have ht' := mem_ball_zero_iff.1 ht
  have h1 : 0 < 1 - ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]
  rcases eq_or_ne (deriv f t) 0 with h0 | h0
  · rw [h0, norm_zero, mul_zero]; positivity
  have hd : HasDerivAt (fun z => f (mob t z)) (deriv f t * ((1 - ‖t‖ ^ 2 : ℝ) : ℂ)) 0 := by
    refine HasDerivAt.comp (h₂ := f) 0 ?_ (hasDerivAt_mob t)
    rw [mob_zero]
    exact (hf.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
  have hp := norm_pos_iff.2 h0
  have h2 : lam X (f t) ≤ 2 / (‖deriv f t‖ * (1 - ‖t‖ ^ 2)) := by
    refine csInf_le (lam_bdd _ _) ⟨fun z => f (mob t z), hf.comp (differentiableOn_mob ht') (mapsTo_mob ht'),
      hm.comp (mapsTo_mob ht'), by simp [mob_zero], ?_, ?_⟩
    · rw [hd.deriv]; exact mul_ne_zero h0 (by exact_mod_cast h1.ne')
    · rw [hd.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.le]
  calc _ ≤ 2 / (‖deriv f t‖ * (1 - ‖t‖ ^ 2)) * ‖deriv f t‖ := by gcongr
    _ = _ := by field_simp

lemma lam_nonempty {X : Set ℂ} (hX : IsOpen X) {z : ℂ} (hz : z ∈ X) :
    {l | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) X ∧ f 0 = z ∧ deriv f 0 ≠ 0 ∧
      l = 2 / ‖deriv f 0‖}.Nonempty := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hX z hz
  have hd : HasDerivAt (fun w : ℂ => z + ε * w) (ε : ℂ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (ε : ℂ)).const_add z
  refine ⟨_, fun w => z + ε * w, by fun_prop, fun w hw => hb ?_, by simp, ?_, rfl⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    have := mem_ball_zero_iff.1 hw
    nlinarith
  · rw [hd.deriv]; exact_mod_cast hε.ne'

/-- `λ_X ≥ λ_Y` for `X ⊆ Y`. -/
lemma lam_anti {X Y : Set ℂ} (hX : IsOpen X) (hXY : X ⊆ Y) {z : ℂ} (hz : z ∈ X) : lam Y z ≤ lam X z :=
  csInf_le_csInf (lam_bdd _ _) (lam_nonempty hX hz)
    (by rintro _ ⟨f, h1, h2, h3, h4, rfl⟩; exact ⟨f, h1, h2.mono_right hXY, h3, h4, rfl⟩)

/-- The universal covering is a local isometry. -/
lemma Univ.lam_mul {X : Set ℂ} {P : ℂ → ℂ} (h : Univ X P) (hX : IsOpen X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    lam X (P z) * ‖deriv P z‖ = 2 / (1 - ‖z‖ ^ 2) := by
  refine le_antisymm (lam_mul_le h.diff h.maps hz) ?_
  have hp := norm_pos_iff.2 (h.deriv_ne z hz)
  have hz' := mem_ball_zero_iff.1 hz
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [← div_le_iff₀ hp]
  refine le_csInf (lam_nonempty hX (h.maps hz)) ?_
  rintro _ ⟨f, hf, hm, hf0, hf', rfl⟩
  obtain ⟨F, hF, hFm, hPF, hF0⟩ := h.lift f hf hm 0 h00 z hz hf0.symm
  have h2 := norm_deriv_le_pick hF hFm
  have h3 : deriv f 0 = deriv P z * deriv F 0 := by
    have h6 : HasDerivAt P (deriv P z) (F 0) := by
      rw [hF0]; exact (h.diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h7 := h6.comp 0 (hF.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h8 : P ∘ F =ᶠ[𝓝 0] f := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using hPF z hz
    exact (h7.congr_of_eventuallyEq h8.symm).deriv
  rw [hF0] at h2
  have h4 : 0 < ‖deriv f 0‖ := norm_pos_iff.2 hf'
  rw [div_div]
  refine div_le_div_of_nonneg_left (by norm_num) h4 ?_
  rw [h3, norm_mul]
  nlinarith


end GeneralMultibrot.CanonicalHyperbolic
