/-
Degree-neutral logarithmic length comparison and genuine satellite
starting position. Adapted from Kurik MLC/Centers.lean §§2.8,10.5,
Apache-2.0 pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
-/
module
public import GeneralMultibrot.SatelliteHempelDensity
public import GeneralMultibrot.ActualMotionBasinRetraction
public import GeneralMultibrot.UnboundedActualCenterSigma
public import GeneralMultibrot.SatelliteActualAdmissibleRetraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ENNReal NNReal unitInterval
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedPuncturedArea
open GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.SatelliteHempelDensity
open GeneralMultibrot.UnboundedActualCenterSigma
open GeneralMultibrot.SatelliteActualAdmissibleRetraction GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.SatelliteReversePhysicalLength
set_option maxHeartbeats 4000000
/-- the constant of Hempel's bound -/
noncomputable def A0 : ℝ := open Classical in if h : HempelBound then h.choose else 1

lemma A0_pos : 0 < A0 := by
  unfold A0; split_ifs with h
  · exact h.choose_spec.1
  · exact one_pos

lemma A0_spec (h : HempelBound) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : 1 / (‖z‖ * (A0 + |Real.log ‖z‖|)) ≤ lam {0, 1}ᶜ z := by
  rw [A0, dite_eq_left h]; exact h.choose_spec.2 z h0 h1

variable {W : Set ℂ} {w w' z : ℂ}

/-- the density of `ℂ \\ W` is at least that of the plane without two points of `W`, with Hempel's bound -/
lemma lam_lower (hH : HempelBound) (hW : W.Finite) (hw : w ∈ W) (hw' : w' ∈ W) (hne : w' ≠ w) (hz : z ∉ W) :
    1 / ‖z - w‖ ≤ (A0 + |Real.log ‖(z - w) / (w' - w)‖|) * lam Wᶜ z := by
  have hd : w' - w ≠ 0 := sub_ne_zero.2 hne
  have hzw : z - w ≠ 0 := sub_ne_zero.2 fun h => hz (h ▸ hw)
  have hzw' : z ≠ w' := fun h => hz (h ▸ hw')
  have hm : MapsTo (fun z => (z - w) / (w' - w)) Wᶜ ({0, 1} : Set ℂ)ᶜ := by
    intro x hx h
    rcases h with h | h
    · rw [div_eq_zero_iff] at h
      rcases h with h | h
      · exact hx (by rw [sub_eq_zero.1 h]; exact hw)
      · exact hd h
    · rw [mem_singleton_iff, div_eq_one_iff_eq hd] at h
      exact hx (by rw [sub_left_inj.1 h]; exact hw')
  have h1 := lam_comp_le hW.isClosed.isOpen_compl (h := fun z => (z - w) / (w' - w)) (by fun_prop) hm (z := z) hz
  have h2 : deriv (fun z => (z - w) / (w' - w)) z = 1 / (w' - w) := by
    simp
  have h3 := A0_spec hH (z := (z - w) / (w' - w)) (div_ne_zero hzw hd) (fun h => hzw' (sub_left_inj.1 ((div_eq_one_iff_eq hd).1 h)))
  rw [h2] at h1
  have hA := A0_pos
  have hzp := norm_pos_iff.2 hzw
  have hdp := norm_pos_iff.2 hd
  set y := A0 + |Real.log ‖(z - w) / (w' - w)‖| with hy
  have hy0 : 0 < y := by have := abs_nonneg (Real.log ‖(z - w) / (w' - w)‖); linarith
  have h4 : 1 / (‖(z - w) / (w' - w)‖ * y) * ‖1 / (w' - w)‖ ≤ lam Wᶜ z :=
    (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h1
  have h5 : 1 / (‖(z - w) / (w' - w)‖ * y) * ‖1 / (w' - w)‖ = 1 / ‖z - w‖ / y := by
    rw [norm_div, norm_div, norm_one]; field_simp
  rw [h5, div_le_iff₀ hy0] at h4
  linarith

/-- **(2.8) along a path**: `A₀ + |log |g||` for `g = (z - w)/(w' - w)` grows at most by the factor `e^ℓ` along a path of
hyperbolic length `ℓ` in `ℂ \\ W`. -/
lemma growth_log (hH : HempelBound) (hW : W.Finite) (hw : w ∈ W) (hw' : w' ∈ W) (hne : w' ≠ w) {γ : ℝ → ℂ}
    (hγ : LocallyLipschitz γ) (hav : ∀ t, γ t ∉ W) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hl : len (lam Wᶜ) γ 0 1 ≤ ENNReal.ofReal ℓ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    A0 + |Real.log ‖(γ t - w) / (w' - w)‖| ≤ Real.exp ℓ * (A0 + |Real.log ‖(γ 0 - w) / (w' - w)‖|) := by
  have hd : w' - w ≠ 0 := sub_ne_zero.2 hne
  have hγw : ∀ s, γ s - w ≠ 0 := fun s h => hav s (by rw [sub_eq_zero.1 h]; exact hw)
  have hA := A0_pos
  set v : ℝ → ℝ := fun s => Real.log ‖(γ s - w) / (w' - w)‖ with hv
  set y : ℝ → ℝ := fun s => A0 + |v s| with hy
  have hy0 : ∀ s, 0 < y s := fun s => by have := abs_nonneg (v s); simp only [hy]; linarith
  have hvl : LocallyLipschitz v := by
    refine ll_comp (φ := fun z => Real.log ‖(z - w) / (w' - w)‖) hγ fun s => ?_
    have h1 : ContDiffAt ℝ 1 (fun z : ℂ => (z - w) / (w' - w)) (γ s) := by fun_prop
    have h2 := div_ne_zero (hγw s) hd
    exact (h1.norm ℝ h2).log (norm_ne_zero_iff.2 h2)
  have hyl : LocallyLipschitz y := by
    have h1 : LocallyLipschitz fun s => |v s| := (lipschitzWith_one_norm (E := ℝ)).locallyLipschitz.comp hvl
    exact (LocallyLipschitz.const A0).add h1
  have hul : LocallyLipschitz fun s => Real.log (y s) :=
    ll_comp (φ := Real.log) hyl fun s => Real.contDiffAt_log.2 (hy0 s).ne'
  have hvd : ∀ᵐ s, DifferentiableAt ℝ v s := by
    filter_upwards [ae_diff (Complex.ofRealCLM.lipschitzWith.locallyLipschitz.comp hvl)] with s hs
    exact (Complex.reCLM.differentiableAt.comp s hs : DifferentiableAt ℝ (fun r => (((v r : ℝ) : ℂ)).re) s)
  have hyd : ∀ᵐ s, DifferentiableAt ℝ y s := by
    filter_upwards [ae_diff (Complex.ofRealCLM.lipschitzWith.locallyLipschitz.comp hyl)] with s hs
    exact (Complex.reCLM.differentiableAt.comp s hs : DifferentiableAt ℝ (fun r => (((y r : ℝ) : ℂ)).re) s)
  have h1 := ftc hul ht.1 (g := fun s => ENNReal.ofReal (lam Wᶜ (γ s)) * ‖deriv γ s‖ₑ) (by
    filter_upwards [ae_diff hγ, hvd, hyd] with s hs hvs hys _ _
    have h2 : |deriv y s| ≤ |deriv v s| := by
      have := norm_deriv_le_of (M := 1) hvs hys (Eventually.of_forall fun r => by
        simp only [hy, add_sub_add_left_eq_sub, one_mul, Real.norm_eq_abs]; exact abs_abs_sub_abs_le _ _)
      simpa using this
    have h3 : |deriv v s| ≤ ‖deriv γ s‖ / ‖γ s - w‖ := by
      have h4 : HasDerivAt (fun r => (γ r - w) / (w' - w)) (deriv γ s / (w' - w)) s := (hs.hasDerivAt.sub_const w).div_const _
      have h5 := div_ne_zero (hγw s) hd
      have h6 : v = fun r => Real.log (‖(γ r - w) / (w' - w)‖ ^ 2) / 2 := by
        funext r; rw [Real.log_pow]; push_cast; ring
      have h7 := (h4.norm_sq.log (by positivity)).div_const 2
      rw [← h6] at h7
      rw [h7.deriv]
      have h8 := abs_real_inner_le_norm ((γ s - w) / (w' - w)) (deriv γ s / (w' - w))
      rw [abs_div, abs_div, abs_mul, abs_two, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖(γ s - w) / (w' - w)‖ ^ 2)]
      have h9 := norm_pos_iff.2 (hγw s)
      have h10 := norm_pos_iff.2 hd
      calc _ ≤ 2 * (‖(γ s - w) / (w' - w)‖ * ‖deriv γ s / (w' - w)‖) / ‖(γ s - w) / (w' - w)‖ ^ 2 / 2 := by gcongr
        _ = ‖deriv γ s‖ / ‖γ s - w‖ := by rw [norm_div, norm_div]; field_simp
    rw [(hys.hasDerivAt.log (hy0 s).ne').deriv, ← ofReal_norm, ← ENNReal.ofReal_mul (lam_nonneg _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (hy0 s)]
    have h4 := lam_lower hH hW hw hw' hne (hav s)
    calc deriv y s ≤ |deriv y s| := le_abs_self _
      _ ≤ 1 / ‖γ s - w‖ * ‖deriv γ s‖ := by rw [one_div_mul_eq_div]; exact h2.trans h3
      _ ≤ (y s * lam Wᶜ (γ s)) * ‖deriv γ s‖ := by gcongr
      _ = _ := by ring)
  have h2 : Real.log (y t) - Real.log (y 0) ≤ ℓ := by
    have h3 := h1.trans ((len_sub (lam Wᶜ) γ le_rfl ht.2).trans hl)
    exact (ENNReal.ofReal_le_ofReal_iff hℓ).1 h3
  change y t ≤ Real.exp ℓ * y 0
  rw [← Real.log_le_log_iff (hy0 t) (mul_pos (Real.exp_pos _) (hy0 0)), Real.log_mul (Real.exp_pos _).ne' (hy0 0).ne', Real.log_exp]
  linarith

/-- the starting point has a bounded position with respect to each point of `W` -/
def St (W : Set ℂ) (C : ℝ) (z : ℂ) : Prop := ∀ w ∈ W, ∃ w' ∈ W, w' ≠ w ∧ |Real.log ‖(z - w) / (w' - w)‖| ≤ C

/-- **First step of Section 10.5**: from the hyperbolic length `ℓ` in `ℂ \\ W` to the `W`-length, at most `C e^{2ℓ}`. -/
theorem W_length (hH : HempelBound) (hW : W.Finite) (hW0 : W.Nonempty) {C : ℝ} (hC : 0 ≤ C) {γ : ℝ → ℂ} (hγ : LocallyLipschitz γ)
    (hav : ∀ t, γ t ∉ W) (h0 : St W C (γ 0)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hl : len (lam Wᶜ) γ 0 1 ≤ ENNReal.ofReal ℓ) :
    len (ed W) γ 0 1 ≤ ENNReal.ofReal ((A0 + C) * Real.exp (2 * ℓ)) := by
  have hA := A0_pos
  have h1 : ∀ t ∈ Icc (0:ℝ) 1, ed W (γ t) ≤ (Real.exp ℓ * (A0 + C)) * lam Wᶜ (γ t) := fun t ht => by
    obtain ⟨w, hw, hwd⟩ := hW.isClosed.exists_infDist_eq_dist hW0 (γ t)
    obtain ⟨w', hw', hne, h2⟩ := h0 w hw
    rw [ed, hwd, dist_eq_norm, inv_eq_one_div]
    refine (lam_lower hH hW hw hw' hne (hav t)).trans (mul_le_mul_of_nonneg_right ?_ (lam_nonneg _ _))
    refine (growth_log hH hW hw hw' hne hγ hav hℓ hl ht).trans ?_
    gcongr
  refine (len_mono (by positivity) h1).trans ?_
  refine (mul_le_mul_right hl _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ℓ ≤ Real.exp ℓ := by linarith [Real.add_one_le_exp ℓ]
  calc Real.exp ℓ * (A0 + C) * ℓ ≤ Real.exp ℓ * (A0 + C) * Real.exp ℓ := by gcongr
    _ = (A0 + C) * Real.exp (2 * ℓ) := by rw [two_mul, Real.exp_add]; ring

lemma start_bound {B : ℂ → ℂ} (hd : DifferentiableOn ℂ B (ball 0 1)) (hi : InjOn B (ball 0 1)) {W : Set ℂ} (h0 : B 0 ∈ W)
    (hW : ∀ m ∈ ball (0 : ℂ) 1, B m ∈ W → m = 0) (hs : ∃ w ∈ W, w ≠ B 0 ∧ ‖w - B 0‖ ≤ 128 * ‖deriv B 0‖) {b : ℂ} (hb : ‖b‖ = 1 / 2) :
    St W 8 (B b) := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hb1 : b ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hb]; norm_num
  set r := ‖deriv B 0‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hd hi h00)
  -- distances from `B b`
  have h1 : ‖B b - B 0‖ ≤ 2 * r := by
    refine (UnboundedKoebeGrowth.growth hd hi (by rw [hb]; norm_num)).trans (le_of_eq ?_)
    rw [hb]; ring
  have h2 : r / 8 ≤ ‖B b - B 0‖ := by
    have := koebe_out hd hi (a := 0) (r := 1 / 2) (x := B b) (by norm_num) (ball_subset_ball (by norm_num)) fun m hm h => by
      rw [hi (ball_subset_ball (by norm_num) hm) hb1 h, mem_ball_zero_iff, hb] at hm; exact lt_irrefl _ hm
    linarith
  have hsub : ball b (1 / 2) ⊆ ball (0 : ℂ) 1 := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right, hb]; norm_num
  have h0b : ∀ m ∈ ball b (1 / 2), m ≠ 0 := by
    rintro m hm rfl; rw [mem_ball, dist_zero_left, hb] at hm; exact lt_irrefl _ hm
  have h3 : ∀ w ∈ W, w ≠ B 0 → r / 54 ≤ ‖B b - w‖ := fun w hw _ => by
    have h4 := koebe_out hd hi (a := b) (r := 1 / 2) (x := w) (by norm_num) hsub fun m hm h =>
      h0b m hm (hW m (hsub hm) (h ▸ hw))
    have h5 := (UnboundedKoebeGrowth.distortion hd hi (z := b) (by rw [hb]; norm_num)).2
    rw [hb] at h5
    rw [norm_sub_rev]
    norm_num at h5
    linarith
  have h4 : ∀ w ∈ W, w ≠ B 0 → r / 4 ≤ ‖w - B 0‖ := fun w hw hne => by
    have := koebe_out hd hi (a := 0) (r := 1) (x := w) one_pos subset_rfl fun m hm h => by
      rw [← h] at hw; exact hne (by rw [← h, hW m hm hw])
    linarith
  -- logarithms
  have hlog : ∀ x : ℝ, 1 / 1024 ≤ x → x ≤ 1024 → |Real.log x| ≤ 8 := fun x hx1 hx2 => by
    have h5 : Real.log 1024 ≤ 8 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    have hx0 : 0 < x := by linarith
    rw [abs_le]
    constructor
    · have h6 := Real.log_le_log (by norm_num) hx1
      rw [one_div, Real.log_inv] at h6; linarith
    · exact (Real.log_le_log hx0 hx2).trans h5
  intro w hw
  rcases eq_or_ne w (B 0) with rfl | hne
  · obtain ⟨w', hw', hne', h5⟩ := hs
    refine ⟨w', hw', hne', hlog _ ?_ ?_⟩
    · have h6 := h4 w' hw' hne'
      rw [norm_div, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    · have h6 := h4 w' hw' hne'
      rw [norm_div, div_le_iff₀ (by linarith)]; linarith
  · have h6 := h4 w hw hne
    refine ⟨B 0, h0, hne.symm, hlog _ ?_ ?_⟩
    · rw [norm_div, norm_sub_rev (B 0) w, div_le_div_iff₀ (by norm_num) (by linarith)]
      have h7 := h3 w hw hne
      have h8 := norm_sub_le (B b - B 0) (B b - w)
      rw [show B b - B 0 - (B b - w) = w - B 0 by ring] at h8
      linarith
    · rw [norm_div, norm_sub_rev (B 0) w, div_le_iff₀ (by linarith)]
      have h8 := norm_sub_le (B b - B 0) (w - B 0)
      rw [show B b - B 0 - (w - B 0) = B b - w by ring] at h8
      linarith

/-- Actual position at the critical half-radius of a genuine satellite
center. All possible marks are included, not only the adjacent mark. -/
theorem actual_satellite_start {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c)
    (ht:∃ i:ℕ,0 < i ∧ i < p ∧(closure (fatouComponent d c 0)∩
      closure (fatouComponent d c (orbitPoint d c 0 i))).Nonempty)
    {b:ℂ} (hb:‖b‖=1/2):St (centerMarks d c) 8 (G.H 0 b):=by
  have S:=actual_phase_sys hd hc G
  have hW:=actual_phase_marks_eq hc G
  obtain ⟨B,e⟩:=G.chart 0 hc.periodic.1.le
  have h0:G.H 0 0=0:=by rw [e,B.base];rfl
  apply start_bound (S.diff 0 S.pos) (S.inj 0 S.pos)
  · rw [←hW];exact ⟨0,S.pos,rfl⟩
  · intro m hm hh
    rw [←hW] at hh
    obtain ⟨i,hi,he⟩:=hh
    exact (S.eq_of_eq S.pos hi (mem_ball_zero_iff.1 hm) (by simp) he).2
  · obtain ⟨i,hi,hip,hσ⟩:=actual_center_contact_near_mark hd hc G ht
    obtain ⟨D,hD⟩:=G.chart i hip.le
    have hM:orbitPoint d c 0 i=G.H i 0:=by rw [hD,D.base];rfl
    refine ⟨orbitPoint d c 0 i,⟨i,rfl⟩,?_,?_⟩
    · intro he
      rw [hM] at he
      exact hi.ne' ((S.eq_of_eq hip S.pos (by simp) (by simp) he).1)
    · rw [h0,sub_zero];exact hσ.le
  · exact hb
end GeneralMultibrot.SatelliteReversePhysicalLength
