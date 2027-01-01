/- Degree-free metric QC and Jacobian inequalities, adapted from Kaarel
Kurik, MLC/GehrB and MLC/BersRB (pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0). Proven from actual local metric QC. -/
module
public import GeneralMultibrot.ActualMotionAnalyticLift
public import GeneralMultibrot.ActualMetricQCLines
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ENNReal ComplexConjugate
namespace GeneralMultibrot.ActualMetricQCCore
set_option maxHeartbeats 3000000
variable {N : Set ℂ} {ψ : ℂ → ℂ} {H : ℝ}

/-- multiplication by `i` -/
noncomputable def rotI : ℂ ≃ₗᵢ[ℝ] ℂ := rotation ⟨I, by simp [Submonoid.unitSphere]⟩

@[simp] lemma rotI_apply (z : ℂ) : rotI z = I * z := rfl

lemma MQc.rot (h : MQc N ψ H) : MQc (rotI ⁻¹' N) (ψ ∘ rotI) H where
  isOpen := h.isOpen.preimage rotI.continuous
  cont := h.cont.comp rotI.continuous.continuousOn fun _ hz => hz
  inj := fun z hz w hw e => rotI.injective (h.inj hz hw e)
  met := fun z hz => (h.met _ hz).mono fun r hr a b ha hb => hr _ _ (by rw [rotI.dist_map]; exact ha) (by rw [rotI.dist_map]; exact hb)


/-- **the dilatation**: at a point of differentiability, `|Dψ v| ≤ H |Dψ w|` for `|v| = |w|` -/
theorem MQc.dilatation (h : MQc N ψ H) {z : ℂ} (hz : z ∈ N) (hd : DifferentiableAt ℝ ψ z) {v w : ℂ} (hvw : ‖v‖ = ‖w‖) : ‖fderiv ℝ ψ z v‖ ≤ H * ‖fderiv ℝ ψ z w‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · have : w = 0 := by simpa using hvw.symm
    simp [this]
  have lim : ∀ u : ℂ, Tendsto (fun t : ℝ => t⁻¹ * dist (ψ (z + t • u)) (ψ z)) (𝓝[>] 0) (𝓝 ‖fderiv ℝ ψ z u‖) := fun u => by
    have h1 := (hd.hasFDerivAt.hasLineDerivAt u).tendsto_slope_zero_right.norm
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_of_lt ht), dist_eq_norm]
  have h2 : Tendsto (fun t : ℝ => t * ‖v‖) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht (norm_pos_iff.2 hv)⟩
    have := (continuous_mul_const ‖v‖).tendsto (0 : ℝ) |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine le_of_tendsto_of_tendsto (lim v) ((lim w).const_mul H) ?_
  filter_upwards [h2.eventually (h.met z hz), self_mem_nhdsWithin] with t k1 ht
  have ht0 : 0 < t := ht
  have k2 : ∀ u : ℂ, dist (z + t • u) z = t * ‖u‖ := fun u => by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
  have k3 := k1 (z + t • v) (z + t • w) (k2 v) (by rw [k2, hvw])
  calc _ ≤ t⁻¹ * (H * dist (ψ (z + t • w)) (ψ z)) := by gcongr
    _ = _ := by ring



open GeneralMultibrot.ActualMotionBersDifferential (wir wir_apply wir_of det_wir exists_dir)
noncomputable def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := (1/2 : ℂ) * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)
noncomputable def dzbar (f : ℂ → ℂ) (z : ℂ) : ℂ := (1/2 : ℂ) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

lemma wir_dz (f : ℂ → ℂ) (z : ℂ) : wir (dz f z) (dzbar f z) = fderiv ℝ f z := by
  ext v
  rw [wir_of (fderiv ℝ f z) v, wir_apply, dz, dzbar, div_I]; ring

/-- the Jacobian determinant is `|∂f|² - |∂̄f|²` -/
theorem det_eq (f : ℂ → ℂ) (z : ℂ) : (fderiv ℝ f z).det = ‖dz f z‖ ^ 2 - ‖dzbar f z‖ ^ 2 := by rw [← det_wir, wir_dz]


lemma norm_wir_le (a b : ℂ) : ‖wir a b‖ ≤ ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [wir_apply]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj]; ring

/-- the directions of maximal and minimal stretching -/
lemma exists_dirs (a b : ℂ) : ∃ v w : ℂ, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ‖wir a b v‖ = ‖a‖ + ‖b‖ ∧ ‖wir a b w‖ = |‖a‖ - ‖b‖| := by
  have key : ∀ ω : ℂ, ‖ω‖ = 1 → ∃ v : ℂ, ‖v‖ = 1 ∧ ‖wir a b v‖ = ‖a + b * ω‖ := fun ω hω => by
    obtain ⟨e, he, h1⟩ := exists_dir hω
    have he' : (‖e‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 he)
    refine ⟨e / ‖e‖, by rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 he)], ?_⟩
    have h2 : wir a b (e / ‖e‖) = (a + b * ω) * (e / ‖e‖) := by
      rw [wir_apply, map_div₀, conj_ofReal, ← h1]; field_simp
    rw [h2, norm_mul, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 he), mul_one]
  have hω : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ‖a + b * ω‖ = ‖a‖ + ‖b‖ ∧ ‖a + b * -ω‖ = |‖a‖ - ‖b‖| := by
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨1, norm_one, by simp, by simp⟩
    rcases eq_or_ne b 0 with rfl | hb
    · exact ⟨1, norm_one, by simp, by simp⟩
    have ha' : (‖a‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha)
    have h1 : ‖a / ‖a‖‖ = 1 := by rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 ha)]
    refine ⟨a / ‖a‖ * (‖b‖ / b), by rw [norm_mul, h1, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hb), one_mul], ?_, ?_⟩
    · have : a + b * (a / ‖a‖ * (‖b‖ / b)) = ((‖a‖ + ‖b‖ : ℝ) : ℂ) * (a / ‖a‖) := by push_cast; field_simp
      rw [this, norm_mul, h1, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    · have : a + b * -(a / ‖a‖ * (‖b‖ / b)) = ((‖a‖ - ‖b‖ : ℝ) : ℂ) * (a / ‖a‖) := by push_cast; field_simp; ring
      rw [this, norm_mul, h1, mul_one, norm_real, Real.norm_eq_abs]
  obtain ⟨ω, h1, h2, h3⟩ := hω
  obtain ⟨v, v1, v2⟩ := key ω h1
  obtain ⟨w, w1, w2⟩ := key (-ω) (by rwa [norm_neg])
  exact ⟨v, w, v1, w1, v2.trans h2, w2.trans h3⟩


/-- **the determinant form of the dilatation**, wherever `ψ` is differentiable -/
theorem sq_norm_le_det (h : MQc N ψ H) {z : ℂ} (hz : z ∈ N) (hd : DifferentiableAt ℝ ψ z) : ‖fderiv ℝ ψ z‖ ^ 2 ≤ H * |(fderiv ℝ ψ z).det| := by
  obtain ⟨v, w, hv, hw, h1, h2⟩ := exists_dirs (dz ψ z) (dzbar ψ z)
  have h3 := h.dilatation hz hd (hv.trans hw.symm)
  have h4 := norm_wir_le (dz ψ z) (dzbar ψ z)
  rw [wir_dz] at h1 h2 h4
  rw [h1, h2] at h3
  rw [det_eq, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖dz ψ z‖ + ‖dzbar ψ z‖)]
  calc ‖fderiv ℝ ψ z‖ ^ 2 ≤ (‖dz ψ z‖ + ‖dzbar ψ z‖) * (‖dz ψ z‖ + ‖dzbar ψ z‖) := by rw [sq]; gcongr
    _ ≤ (‖dz ψ z‖ + ‖dzbar ψ z‖) * (H * |‖dz ψ z‖ - ‖dzbar ψ z‖|) := by gcongr
    _ = _ := by ring


end GeneralMultibrot.ActualMetricQCCore
