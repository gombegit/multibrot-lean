/- Adapted from Kaarel Kurik, MLC/Contain.lean §§3–4, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. License: ported/LICENSE-Kurik-Apache-2.0. Genuine short crosscuts outside an arbitrary compact full continuum with no local connectivity assumption, using conformal area and polar integrals. -/
module
public import GeneralMultibrot.UnboundedPLYExterior
public import GeneralMultibrot.UnboundedPLYCylinder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualContain
open GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 3800000
/-! ## 3. Short arcs around a direction (length-area) -/

/-- the point of the circle of radius `r` about `0` with angle `θ` -/
noncomputable def cp (r θ : ℝ) : ℂ := r * exp (θ * I)

lemma norm_cp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖cp r θ‖ = r := by
  rw [cp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

lemma cp_cont : Continuous fun x : ℝ × ℝ => cp x.1 x.2 := by unfold cp; fun_prop

lemma one_lt_cp {r : ℝ} (hr : 0 < r) (θ : ℝ) : 1 < ‖1 + cp r θ‖ ↔ -(r / 2) < Real.cos θ := by
  have h1 : ‖1 + cp r θ‖ ^ 2 = 1 + r * (r + 2 * Real.cos θ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, cp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
    have e1 : (Complex.cos θ).re = Real.cos θ := Complex.cos_ofReal_re θ
    have e2 : (Complex.sin θ).re = Real.sin θ := Complex.sin_ofReal_re θ
    rw [e1]
    rw [e2]
    have := Real.sin_sq_add_cos_sq θ
    linear_combination r ^ 2 * this
  rw [← one_lt_sq_iff₀ (norm_nonneg _), h1]
  constructor
  · intro h
    have : 0 < r + 2 * Real.cos θ := by
      by_contra! h2
      nlinarith
    linarith
  · intro h
    have : 0 < r * (r + 2 * Real.cos θ) := mul_pos hr (by linarith)
    linarith

/-- the angles of the arc outside the unit disk -/
def Ar (r : ℝ) : Set ℝ := {θ | θ ∈ Ioo (-π) π ∧ 1 < ‖1 + cp r θ‖}

lemma Ar_open (r : ℝ) : IsOpen (Ar r) := by
  have h : IsOpen {θ : ℝ | 1 < ‖1 + cp r θ‖} := isOpen_lt continuous_const (by unfold cp; fun_prop)
  exact isOpen_Ioo.inter h

lemma Ar_conn {r : ℝ} (hr : 0 < r) : (Ar r).OrdConnected := by
  refine ⟨fun a ha b hb θ hθ => ⟨⟨ha.1.1.trans_le hθ.1, hθ.2.trans_lt hb.1.2⟩, ?_⟩⟩
  rw [one_lt_cp hr]
  have h1 := (one_lt_cp hr a).1 ha.2
  have h2 := (one_lt_cp hr b).1 hb.2
  rw [← Real.cos_abs] at h1 h2 ⊢
  have ha' : |a| ≤ π := abs_le.2 ⟨ha.1.1.le, ha.1.2.le⟩
  have hb' : |b| ≤ π := abs_le.2 ⟨hb.1.1.le, hb.1.2.le⟩
  rcases le_total |a| |b| with h | h
  · exact h2.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hb' ((abs_le_max_abs_abs hθ.1 hθ.2).trans (max_le h le_rfl)))
  · exact h1.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ha' ((abs_le_max_abs_abs hθ.1 hθ.2).trans (max_le le_rfl h)))

/-- the outside of the unit disk, seen from the point `1` of the circle -/
def Os : Set ℂ := {z | 1 < ‖1 + z‖}

lemma Os_open : IsOpen Os := isOpen_lt continuous_const (by fun_prop)

lemma lint_inv {r₁ c : ℝ} (hr : 0 < r₁) (hc : 0 < c) : ∫⁻ r in Ioo 0 r₁, ENNReal.ofReal (c / r) = ⊤ := by
  by_contra h
  have hm : AEStronglyMeasurable (fun r : ℝ => c / r) (volume.restrict (Ioo 0 r₁)) := (measurable_const.div measurable_id).aestronglyMeasurable
  have h1 : IntegrableOn (fun r : ℝ => c / r) (Ioo 0 r₁) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => (div_pos hc hr.1).le)]
    exact lt_top_iff_ne_top.2 h
  have h2 : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo 0 r₁) := by
    have := h1.const_mul c⁻¹
    refine this.congr (Eventually.of_forall fun r => ?_)
    simp only; field_simp
  have h3 : IntervalIntegrable (fun r : ℝ => r⁻¹) volume 0 r₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le]; exact h2
  rw [intervalIntegrable_inv_iff] at h3
  rcases h3 with h3 | h3
  · exact hr.ne h3
  · exact h3 left_mem_uIcc

/-- Cauchy-Schwarz on a set of measure at most `2π` -/
lemma cs {f : ℝ → ℝ≥0∞} (hf : Measurable f) {ε : ℝ≥0∞} {S : Set ℝ} (hS : S ⊆ Ioo (-π) π) (h : ε ≤ ∫⁻ θ in S, f θ) :
    ε ^ 2 ≤ ENNReal.ofReal (2 * π) * ∫⁻ θ in S, f θ ^ 2 := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) Real.HolderConjugate.two_two hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul] at h1
  have h2 : volume S ≤ ENNReal.ofReal (2 * π) := (measure_mono hS).trans (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith))
  have h3 := h.trans h1
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / (2 : ℝ))) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc ε ^ 2 ≤ ((∫⁻ θ in S, f θ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * volume S ^ (1 / (2 : ℝ))) ^ 2 := by gcongr
    _ = (∫⁻ θ in S, f θ ^ (2 : ℝ)) * volume S := by rw [mul_pow, hsq, hsq]
    _ ≤ (∫⁻ θ in S, f θ ^ (2 : ℝ)) * ENNReal.ofReal (2 * π) := by gcongr
    _ = _ := by
      rw [mul_comm]; congr 1
      refine lintegral_congr fun θ => ?_
      rw [← ENNReal.rpow_natCast]; norm_num

variable {ψ : ℂ → ℂ}

open Classical in
/-- `|ψ'|` outside the disk, `0` elsewhere -/
noncomputable def dn (ψ : ℂ → ℂ) (z : ℂ) : ℝ := if z ∈ Os then ‖deriv ψ z‖ else 0

lemma dn_meas (hψ : DifferentiableOn ℂ ψ Os) : Measurable (dn ψ) := by
  classical
  have h1 : ContinuousOn (fun z => ‖deriv ψ z‖) Os := (hψ.deriv Os_open).continuousOn.norm
  exact h1.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const Os_open.measurableSet

/-- **Length-area** [Jas26b, Section 12.4]: "by the Cauchy-Schwarz inequality and the finite area of the image near the circle, we may take a sequence of lengths tending to `0`". -/
theorem length_area (hψ : DifferentiableOn ℂ ψ Os) (hi : InjOn ψ Os) {r₁ M : ℝ} (hr₁ : 0 < r₁) (hM : ∀ z ∈ Os, ‖z‖ < r₁ → ‖ψ z‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 < r ∧ r < r₁ ∧ ∫⁻ θ in Ar r, ENNReal.ofReal (r * dn ψ (cp r θ)) < ENNReal.ofReal ε := by
  by_contra! hcon
  have hm := dn_meas hψ
  -- the area
  set g : ℂ → ℝ≥0∞ := (ball (0 : ℂ) r₁).indicator fun z => ENNReal.ofReal (dn ψ z ^ 2) with hg
  have hgm : Measurable g := (ENNReal.measurable_ofReal.comp (hm.pow_const 2)).indicator measurableSet_ball
  have harea : ∫⁻ z, g z ≠ ⊤ := by
    have hO : IsOpen (Os ∩ ball 0 r₁) := Os_open.inter isOpen_ball
    have h1 := GeneralMultibrot.UnboundedPLYCylinder.volume_image hO (hψ.mono inter_subset_left) (hi.mono inter_subset_left)
    have h2 : ∫⁻ z, g z = ∫⁻ z in Os ∩ ball 0 r₁, ENNReal.ofReal (‖deriv ψ z‖ ^ 2) := by
      rw [← lintegral_indicator hO.measurableSet]
      refine lintegral_congr fun z => ?_
      by_cases h3 : z ∈ ball (0 : ℂ) r₁ <;> by_cases h4 : z ∈ Os <;> simp [hg, dn, h3, h4, indicator, -mem_ball]
    rw [h2, ← h1]
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : ℂ)) (r := M)).ne (measure_mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.2 (hM z hz.1 (mem_ball_zero_iff.1 hz.2))
  -- polar coordinates
  have hpol := Complex.lintegral_comp_polarCoord_symm g
  have hsub : Ioo (0 : ℝ) r₁ ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
    rw [polarCoord_target]; exact prod_mono Ioo_subset_Ioi_self subset_rfl
  have hpt : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = cp p.1 p.2 := fun p => by
    rw [Complex.polarCoord_symm_apply, cp, Complex.exp_mul_I]; push_cast; ring
  have h1 : ∫⁻ p in Ioo (0 : ℝ) r₁ ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * g (cp p.1 p.2) ≤ ∫⁻ z, g z := by
    rw [← hpol]
    refine (lintegral_mono_set hsub).trans (le_of_eq (lintegral_congr fun p => ?_))
    rw [hpt, smul_eq_mul]
  have hmp : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (cp p.1 p.2) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hgm.comp cp_cont.measurable)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmp.aemeasurable] at h1
  refine harea (top_le_iff.1 (le_trans ?_ h1))
  rw [← lint_inv hr₁ (show 0 < ε ^ 2 / (2 * π) by positivity)]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := hr.1
  have hfm : Measurable fun θ : ℝ => ENNReal.ofReal (r * dn ψ (cp r θ)) :=
    ENNReal.measurable_ofReal.comp ((hm.comp (by unfold cp; fun_prop : Continuous fun θ : ℝ => cp r θ).measurable).const_mul r)
  have h2 := cs hfm (S := Ar r) (fun θ hθ => hθ.1) (hcon r hr0 hr.2)
  have h3 : ∫⁻ θ in Ar r, ENNReal.ofReal (r * dn ψ (cp r θ)) ^ 2 ≤ ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * g (cp r θ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono_set (fun θ hθ => hθ.1 : Ar r ⊆ Ioo (-π) π)).trans (le_of_eq (lintegral_congr fun θ => ?_))
    have h4 : cp r θ ∈ ball (0 : ℂ) r₁ := by rw [mem_ball_zero_iff, norm_cp hr0.le]; exact hr.2
    rw [hg, indicator_of_mem h4, ENNReal.ofReal_mul hr0.le, mul_pow, sq (ENNReal.ofReal r), mul_assoc]
    congr 2
    rw [ENNReal.ofReal_pow]
    unfold dn; split_ifs <;> simp
  have h4 := h2.trans (mul_le_mul_right h3 _)
  have e1 : ENNReal.ofReal (ε ^ 2 / (2 * π) / r) = (ENNReal.ofReal (2 * π * r))⁻¹ * ENNReal.ofReal ε ^ 2 := by
    rw [← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  rw [e1]
  have e2 : ENNReal.ofReal (2 * π * r) ≠ 0 := by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  calc (ENNReal.ofReal (2 * π * r))⁻¹ * ENNReal.ofReal ε ^ 2
      ≤ (ENNReal.ofReal (2 * π * r))⁻¹ * (ENNReal.ofReal (2 * π) * (ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * g (cp r θ))) := by gcongr
    _ = _ := by
      rw [← mul_assoc (ENNReal.ofReal (2 * π)), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ENNReal.inv_mul_cancel e2 ENNReal.ofReal_ne_top, one_mul]

/-! ## 4. The connecting arcs -/

variable {K : Set ℂ} {φ Θ : ℂ → ℂ} {v : ℂ}

lemma mul_one_add_norm (hv : ‖v‖ = 1) (z : ℂ) : ‖v * (1 + z)‖ = ‖1 + z‖ := by rw [norm_mul, hv, one_mul]

lemma out_diff (X : Ext K φ Θ) (hv : ‖v‖ = 1) : DifferentiableOn ℂ (fun z => φ (v * (1 + z))) Os :=
  X.φ_diff.comp (by fun_prop) fun z hz => by
    show 1 < ‖v * (1 + z)‖; rw [mul_one_add_norm hv]; exact hz

lemma out_inj (X : Ext K φ Θ) (hv : ‖v‖ = 1) : InjOn (fun z => φ (v * (1 + z))) Os := fun x hx y hy h => by
  have hv0 : v ≠ 0 := norm_pos_iff.1 (by rw [hv]; exact one_pos)
  have h1 := X.inj (by change 1<‖v*(1+x)‖;rw [mul_one_add_norm hv]; exact hx) (by change 1<‖v*(1+y)‖;rw [mul_one_add_norm hv]; exact hy) h
  exact add_left_cancel (mul_left_cancel₀ hv0 h1)

/-- the angle of a point of the circle of radius `r` about `v`, outside the disk -/
lemma exists_angle (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {p : ℂ} (hp : 1 < ‖p‖) (h : ‖p - v‖ = r) : ∃ a ∈ Ar r, p = v * (1 + cp r a) := by
  have hv0 : v ≠ 0 := norm_pos_iff.1 (by rw [hv]; exact one_pos)
  have h1 : ‖(p - v) / v‖ = r := by rw [norm_div, hv, div_one, h]
  have h2 : cp r (arg ((p - v) / v)) = (p - v) / v := by
    have := Complex.norm_mul_exp_arg_mul_I ((p - v) / v); rwa [h1] at this
  have h3 : p = v * (1 + cp r (arg ((p - v) / v))) := by rw [h2]; field_simp; ring
  have h4 := Complex.arg_mem_Ioc ((p - v) / v)
  have h5 : 1 < ‖1 + cp r (arg ((p - v) / v))‖ := by rw [← mul_one_add_norm hv, ← h3]; exact hp
  refine ⟨_, ⟨⟨h4.1, lt_of_le_of_ne h4.2 fun he => ?_⟩, h5⟩, h3⟩
  rw [one_lt_cp hr, he, Real.cos_pi] at h5; linarith

/-- the distance on an arc is at most its length -/
lemma arc_dist {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ Os) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hl : ∫⁻ θ in Ar r, ENNReal.ofReal (r * dn ψ (cp r θ)) < ENNReal.ofReal ε) {x b : ℝ} (hx : x ∈ Ar r) (hb : b ∈ Ar r) : ‖ψ (cp r x) - ψ (cp r b)‖ ≤ ε := by
  have hsub : uIcc b x ⊆ Ar r := (Ar_conn hr).uIcc_subset hb hx
  have hO : ∀ θ ∈ Ar r, cp r θ ∈ Os := fun θ hθ => hθ.2
  have hcp : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => cp r θ) (cp r θ * I) θ := fun θ => by
    have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) (1 * I) θ := (ofRealCLM.hasDerivAt (x := θ)).mul_const I
    have h2 := (HasDerivAt.comp θ (Complex.hasDerivAt_exp _) h1).const_mul (r : ℂ)
    rw [one_mul, ← mul_assoc] at h2; exact h2
  have hd : ∀ θ ∈ Ar r, HasDerivAt (fun θ : ℝ => ψ (cp r θ)) (deriv ψ (cp r θ) * (cp r θ * I)) θ := fun θ hθ =>
    HasDerivAt.comp θ (hψ.differentiableAt (Os_open.mem_nhds (hO θ hθ))).hasDerivAt (hcp θ)
  have hcc : Continuous fun θ : ℝ => cp r θ := by unfold cp; fun_prop
  have hdc : ContinuousOn (fun θ : ℝ => deriv ψ (cp r θ) * (cp r θ * I)) (Ar r) :=
    ((hψ.deriv Os_open).continuousOn.comp hcc.continuousOn hO).mul (hcc.mul continuous_const).continuousOn
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := b) (b := x) (fun θ hθ => hd θ (hsub hθ)) (hdc.mono hsub).intervalIntegrable
  rw [← h1, intervalIntegral.norm_intervalIntegral_eq]
  have h2 := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (uIoc b x)) fun θ : ℝ => deriv ψ (cp r θ) * (cp r θ * I)
  have h3 : ∫⁻ θ in uIoc b x, ‖deriv ψ (cp r θ) * (cp r θ * I)‖ₑ ≤ ∫⁻ θ in Ar r, ENNReal.ofReal (r * dn ψ (cp r θ)) := by
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_uIoc fun θ hθ => ?_)) (lintegral_mono_set (uIoc_subset_uIcc.trans hsub))
    have h4 := hO θ (hsub (uIoc_subset_uIcc hθ))
    rw [← ofReal_norm, norm_mul, norm_mul, norm_cp hr.le, norm_I, mul_one, dn, ite_eq_left h4, mul_comm]
  have h4 := (h2.trans h3).trans hl.le
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at h4

lemma seg_mem {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : a + t * (b - a) ∈ uIcc a b := by
  rw [← segment_eq_uIcc, segment_eq_image']
  exact ⟨t, ht, by simp⟩

/-- **The connecting arcs** [Jas26b, Section 12.4]: arbitrarily small circles about the direction `v` have an outer arc whose image is short. -/
theorem short_arc (X : Ext K φ Θ) (hv : ‖v‖ = 1) {r₁ ε : ℝ} (hr₁ : 0 < r₁) (hε : 0 < ε) : ∃ r, 0 < r ∧ r < r₁ ∧ ∀ p q : ℂ, 1 < ‖p‖ → 1 < ‖q‖ →
    ‖p - v‖ = r → ‖q - v‖ = r → ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = φ p ∧ γ 1 = φ q ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ K ∧ ‖γ t - φ q‖ ≤ ε := by
  obtain ⟨M, hM⟩ := X.toExteriorPair.phi_bdd 3
  have hd := out_diff X hv
  obtain ⟨r, hr, hr2, hl⟩ := length_area hd (out_inj X hv) (r₁ := min r₁ 1) (M := M) (by positivity) (fun z hz h => hM _ (by change 1<‖v*(1+z)‖;rw [mul_one_add_norm hv]; exact hz) (by
    rw [mul_one_add_norm hv]
    have := norm_add_le 1 z
    rw [norm_one] at this
    linarith [h.trans_le (min_le_right _ _)])) hε
  refine ⟨r, hr, hr2.trans_le (min_le_left _ _), fun p q hp hq hpv hqv => ?_⟩
  have hr1 := hr2.trans_le (min_le_right _ _)
  obtain ⟨a, ha, rfl⟩ := exists_angle hv hr hr1 hp hpv
  obtain ⟨b, hb, rfl⟩ := exists_angle hv hr hr1 hq hqv
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Ar r := fun t ht =>
    (Ar_conn hr).uIcc_subset ha hb (seg_mem ht)
  have hcc : Continuous fun t : ℝ => cp r (a + t * (b - a)) := by unfold cp; fun_prop
  refine ⟨fun t => φ (v * (1 + cp r (a + t * (b - a)))), hd.continuousOn.comp hcc.continuousOn fun t ht => (hseg t ht).2, by simp, by simp, fun t ht => ⟨?_, ?_⟩⟩
  · exact X.φ_notMem _ (by rw [mul_one_add_norm hv]; exact (hseg t ht).2)
  · exact arc_dist hd hr hε hl (hseg t ht) hb


end GeneralMultibrot.ActualContain
