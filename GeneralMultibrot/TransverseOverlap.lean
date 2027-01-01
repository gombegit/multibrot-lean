/-
Private general-degree Multibrot canonical rectangle buffers.
Kahn–Lyubich, Annals 169 (2009), §2.5 Lemma 2.13. Derive the true
transverse projection measure bound for physical differentiable paths
from Mathlib's non-injective Jacobian image inequality, then derive the
small-overlap metric principle. This does not assume injectivity of
the transverse projection of a path.
-/
module
public import GeneralMultibrot.SmoothPathArclength
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal unitInterval

noncomputable section
namespace GeneralMultibrot.TransverseOverlap
open GeneralMultibrot.GaloisModulus GeneralMultibrot.SmoothPathArclength

/-- Actual Lebesgue measure of transverse real projection of a smooth
complex path is at most its arclength through the given measurable set
of times. Projection need not be injective, nor path nowhere tangent
to the foliation. -/
theorem transverse_image_le_arclength {T : Set ℝ} (hT : MeasurableSet T)
    {γ v : ℝ → ℂ} (hv : ∀ t ∈ T, HasDerivAt γ (v t) t) :
    volume ((fun t => (γ t).re) '' T) ≤ ∫⁻ t in T, ENNReal.ofReal ‖v t‖ := by
  have hd : ∀ t ∈ T, HasFDerivWithinAt (fun t => (γ t).re)
      (ContinuousLinearMap.toSpanSingleton ℝ ((v t).re)) T t := by
    intro t ht
    exact (reCLM.hasFDerivAt.comp_hasDerivAt t (hv t ht)).hasFDerivAt.hasFDerivWithinAt
  apply (addHaar_image_le_lintegral_abs_det_fderiv volume hT hd).trans
  refine lintegral_mono ?_
  intro t
  change ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ ((v t).re)).det| ≤ ENNReal.ofReal ‖v t‖
  rw [ContinuousLinearMap.det_toSpanSingleton]
  exact ENNReal.ofReal_le_ofReal (abs_re_le_norm _)

/-- Smooth physical path with derivative arclength, as an actual
continuous measured path in the plane. -/
def smoothPlanePath (γ v : ℝ → ℂ) (hc : ContinuousOn γ (Icc 0 1)) : MeasuredPath ℂ :=
  ⟨⟨fun t => γ t,continuousOn_iff_continuous_domRestrict.mp hc⟩,arcMeasure v⟩

/-- Times at which the actual plane path lies in a marked support K. -/
def hitTimes (γ : ℝ → ℂ) (K : Set ℂ) : Set ℝ :=
  Icc 0 1 ∩ γ ⁻¹' K

/-- Actual measurable length of the part of a path inside K under the
supported Euclidean metric. -/
theorem support_length (γ v : ℝ → ℂ) (hc : ContinuousOn γ (Icc 0 1))
    {K : Set ℂ} (hK : MeasurableSet K)
    (hv : Measurable fun t : unitInterval => v t) :
    pathLength (smoothPlanePath γ v hc) (K.indicator fun _ => 1) =
      ∫⁻ t in hitTimes γ K, ENNReal.ofReal ‖v t‖ := by
  let G := (smoothPlanePath γ v hc).curve
  have hV : Measurable (fun t : unitInterval => ENNReal.ofReal ‖v t‖) :=
    hv.norm.ennreal_ofReal
  have hM : Measurable (fun t : unitInterval => K.indicator (fun _ : ℂ => (1:ℝ≥0∞)) (G t)) :=
    (measurable_const.indicator hK).comp G.continuous.measurable
  unfold pathLength smoothPlanePath arcMeasure
  change ∫⁻ t : unitInterval, K.indicator (fun _ => (1:ℝ≥0∞)) (G t)
      ∂((volume : Measure unitInterval).withDensity fun t => ENNReal.ofReal ‖v t‖) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hV hM]
  have hEq : (fun t : unitInterval => ENNReal.ofReal ‖v t‖ * K.indicator (fun _ => (1:ℝ≥0∞)) (G t)) =
      (G ⁻¹' K).indicator (fun t => ENNReal.ofReal ‖v t‖) := by
    funext t
    by_cases ht : G t ∈ K
    · simp [ht]
    · simp [ht]
  change ∫⁻ t : unitInterval, (fun t : unitInterval => ENNReal.ofReal ‖v t‖ * K.indicator (fun _ => (1:ℝ≥0∞)) (G t)) t ∂(volume : Measure unitInterval) = _
  rw [hEq,lintegral_indicator (hK.preimage G.continuous.measurable)]
  have he : (Subtype.val : unitInterval → ℝ) '' (G ⁻¹' K) = hitTimes γ K := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.2,hu⟩
    · rintro ⟨ht,hk⟩
      exact ⟨⟨t,ht⟩,hk,rfl⟩
  rw [← he]
  rw [unitInterval.measurePreserving_coe.setLIntegral_comp_emb unitInterval.measurableEmbedding_coe
    (fun t => ENNReal.ofReal ‖v t‖) (G ⁻¹' K)]
  have hs : (Subtype.val : unitInterval → ℝ) '' (G ⁻¹' K) ⊆ unitInterval := by
    rintro _ ⟨x,hx,rfl⟩
    exact x.2
  rw [Measure.restrict_restrict_of_subset hs]

/-- Time set of actual support intersections is measurable. -/
lemma hitTimes_measurable {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1))
    {K : Set ℂ} (hK : MeasurableSet K) : MeasurableSet (hitTimes γ K) := by
  let G : unitInterval → ℂ := fun t => γ t
  have hGc : Continuous G := continuousOn_iff_continuous_domRestrict.mp hc
  have he : hitTimes γ K = Subtype.val '' (G ⁻¹' K) := by
    ext t
    constructor
    · rintro ⟨ht,hg⟩
      exact ⟨(⟨t,ht⟩ : unitInterval),hg,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.2,hu⟩
  rw [he]
  exact unitInterval.measurableEmbedding_coe.measurableSet_image' (hK.preimage hGc.measurable)

/-- A path that crosses transverse width L within a physical support
has supported Euclidean length at least L. -/
theorem smooth_hit_width_le_length (γ v : ℝ → ℂ)
    (hc : ContinuousOn γ (Icc 0 1))
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt γ (v t) t)
    (hvm : Measurable fun t : unitInterval => v t)
    {K : Set ℂ} (hK : MeasurableSet K) :
    volume ((fun t => (γ t).re) '' hitTimes γ K) ≤
      pathLength (smoothPlanePath γ v hc) (K.indicator fun _ => 1) := by
  rw [support_length γ v hc hK hvm]
  exact transverse_image_le_arclength (hitTimes_measurable hc hK) (fun t ht => hv t ht.1)

/-- KL's small-overlap contradiction for an actual family of smooth
physical paths and Euclidean support K of area less than κ. If every
path crosses transverse width at least one, the supported metric is
admissible and forces modulus < κ. Thus some family member crosses
strictly less than that transverse amount. -/
theorem small_overlap (Γ : Set (MeasuredPath ℂ)) {K : Set ℂ}
    (hK : MeasurableSet K) {κ : ℝ≥0∞} (harea : volume K < κ)
    (hΓ : κ ≤ pathModulus volume Γ)
    (hSmooth : ∀ a ∈ Γ, ∃ γ v : ℝ → ℂ, ∃ hc : ContinuousOn γ (Icc 0 1),
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt γ (v t) t) ∧
      Measurable (fun t : unitInterval => v t) ∧ a = smoothPlanePath γ v hc) :
    ∃ a ∈ Γ, ∃ γ v : ℝ → ℂ, ∃ hc : ContinuousOn γ (Icc 0 1),
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt γ (v t) t) ∧
      Measurable (fun t : unitInterval => v t) ∧ a = smoothPlanePath γ v hc ∧
      volume ((fun t => (γ t).re) '' hitTimes γ K) < 1 := by
  classical
  by_contra h
  let ρ : ℂ → ℝ≥0∞ := K.indicator fun _ => 1
  have hρ : admissible Γ ρ := by
    refine ⟨measurable_const.indicator hK,?_⟩
    intro a ha
    obtain ⟨γ,v,hc,hv,hvm,rfl⟩ := hSmooth a ha
    have hl : 1 ≤ volume ((fun t => (γ t).re) '' hitTimes γ K) := by
      by_contra H
      exact h ⟨_,ha,γ,v,hc,hv,hvm,rfl,lt_of_not_ge H⟩
    exact hl.trans (smooth_hit_width_le_length γ v hc hv hvm hK)
  have h' := pathModulus_le_area volume hρ
  have heq : (fun x => (ρ x)^2) = ρ := funext fun x => by
    by_cases hx : x ∈ K <;> simp [ρ,hx]
  rw [heq] at h'
  change pathModulus volume Γ ≤ ∫⁻ x, K.indicator (fun _ => (1:ℝ≥0∞)) x ∂volume at h'
  rw [lintegral_indicator_const hK,one_mul] at h'
  exact (not_lt_of_ge (hΓ.trans h')) harea

end GeneralMultibrot.TransverseOverlap
