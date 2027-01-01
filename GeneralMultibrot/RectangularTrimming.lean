/-
Actual rectifiable interior path trimming in a unit-height conformal
rectangle, AL-proof §§5.3 and 8.1. The endpoints are ideal limits,
so the parameter is the open interval; no boundary continuity needed.
-/
module
public import GeneralMultibrot.PhysicalHolomorphicWidth
public import GeneralMultibrot.CanonicalRectangleCrossing
public import GeneralMultibrot.CanonicalIdealRectangle

@[expose] public section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal

noncomputable section
namespace GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.HolomorphicImmersionArea

abbrev I := Ioo (0:ℝ) 1

/-- On the real parameter interval the actual arclength measure is
norm of the real derivative times Lebesgue measure. -/
def smoothCurve (g : ℝ→ℂ) (hg : ContinuousOn g I) : Curve I ℂ :=
  ⟨⟨fun t=>g t,continuousOn_iff_continuous_restrict.1 hg⟩,
    (volume.comap (Subtype.val : I→ℝ)).withDensity (fun t=>‖deriv g t‖ₑ)⟩

def flatMetric (S : Set ℂ) : ℂ→ℝ≥0∞ := S.indicator 1

theorem length_flatMetric {g : ℝ→ℂ} (hg : ContinuousOn g I)
    {S : Set ℂ} (hS : MeasurableSet S) :
    length (smoothCurve g hg) (flatMetric S)=
      ∫⁻ t in I∩g ⁻¹' S,‖deriv g t‖ₑ := by
  let T : Set I := (fun t : I=>g t) ⁻¹' S
  have hc : Continuous (fun t : I=>g t) := continuousOn_iff_continuous_restrict.1 hg
  have hT : MeasurableSet T := hS.preimage hc.measurable
  have hE : (Subtype.val : I→ℝ) '' T=I∩g ⁻¹' S := by
    ext t; constructor
    · rintro ⟨w,hw,rfl⟩; exact ⟨w.2,hw⟩
    · rintro ⟨ht,hs⟩; exact ⟨⟨t,ht⟩,hs,rfl⟩
  have hF : Measurable (fun t : I=>‖deriv g t‖ₑ) :=
    (measurable_deriv g).eNorm.comp measurable_subtype_coe
  unfold length smoothCurve flatMetric
  change (∫⁻ t : I,S.indicator 1 (g t) ∂((volume.comap (Subtype.val : I→ℝ)).withDensity fun t=>‖deriv g t‖ₑ))=_
  rw [lintegral_withDensity_eq_lintegral_mul _ hF (g:=fun t : I=>S.indicator 1 (g t))
    ((measurable_one.indicator hS).comp hc.measurable)]
  have he : (fun t : I=>‖deriv g t‖ₑ*S.indicator 1 (g t))=
      T.indicator (fun t=>‖deriv g t‖ₑ) := by
    funext t; by_cases h : g t∈S <;> simp [T,h]
  change ∫⁻ t : I,‖deriv g t‖ₑ*S.indicator 1 (g t) ∂volume.comap Subtype.val=_
  rw [he,lintegral_indicator hT]
  rw [setLIntegral_subtype (s:=I) measurableSet_Ioo T (fun t : ℝ=>‖deriv g t‖ₑ),hE]

/-- An interval covered by either real or imaginary coordinate on
the selected physical part of a curve requires at least its length
of arclength, by the true one-dimensional area formula. -/
theorem coordinate_image_length {g : ℝ→ℂ} (hg : DifferentiableOn ℝ g I)
    {S : Set ℂ} (hS : MeasurableSet S) (φ : ℂ→L[ℝ] ℝ)
    (hφ : ∀ z,|φ z|≤‖z‖) :
    volume ((φ ∘ g) '' (I∩g ⁻¹' S))≤length (smoothCurve g hg.continuousOn) (flatMetric S) := by
  let E : Set ℝ := I∩g ⁻¹' S
  let T : Set I := (fun t : I=>g t) ⁻¹' S
  have hc := continuousOn_iff_continuous_restrict.1 hg.continuousOn
  have hT : MeasurableSet T := hS.preimage hc.measurable
  have hE : MeasurableSet E := by
    have he : (Subtype.val : I→ℝ) '' T=E := by
      ext t; constructor
      · rintro ⟨w,hw,rfl⟩; exact ⟨w.2,hw⟩
      · rintro ⟨ht,hs⟩; exact ⟨⟨t,ht⟩,hs,rfl⟩
    rw [←he]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image.2 hT
  have hd : ∀ t∈E,HasFDerivWithinAt (φ ∘ g)
      (ContinuousLinearMap.toSpanSingleton ℝ (φ (deriv g t))) E t := fun t ht=>
    ((φ.hasFDerivAt.comp_hasDerivAt t (hg.differentiableAt (isOpen_Ioo.mem_nhds ht.1)).hasDerivAt).hasFDerivAt).hasFDerivWithinAt
  rw [length_flatMetric _ hS]
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume hE hd).trans ?_
  apply setLIntegral_mono' hE
  intro t ht
  rw [←ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa [ContinuousLinearMap.det] using hφ (deriv g t)

/-- Unit arclength in a selected stripe follows from a unit interval
covered by one coordinate. -/
theorem unit_of_coordinate {g : ℝ→ℂ} (hg : DifferentiableOn ℝ g I)
    {S : Set ℂ} (hS : MeasurableSet S) (φ : ℂ→L[ℝ] ℝ)
    (hφ : ∀ z,|φ z|≤‖z‖) {a : ℝ}
    (hc : Ioo a (a+1)⊆(φ ∘ g) '' (I∩g ⁻¹' S)) :
    1≤length (smoothCurve g hg.continuousOn) (flatMetric S) := by
  have h := (measure_mono (μ:=volume) hc).trans (coordinate_image_length hg hS φ hφ)
  rwa [Real.volume_Ioo,add_sub_cancel_left,ENNReal.ofReal_one] at h

/-- Left endpoint loss: any genuine path in the flower rectangle
that connects bottom to top and has one endpoint (at either end) over
[0,2] has unit length in the left width-three window. -/
theorem left_end_trim {B : ℝ} {g : ℝ→ℂ} (hg : DifferentiableOn ℝ g I)
    (hm : MapsTo g I (Ioo 0 B ×ℂ Ioo 0 1))
    (hbot : ∀ t>0,∃ y∈I,(g y).im<t)
    (htop : ∀ t<1,∃ y∈I,t<(g y).im)
    (hleft : ∀ t>2,∃ y∈I,(g y).re<t) :
    1≤length (smoothCurve g hg.continuousOn) (flatMetric (Icc (0:ℝ) 3 ×ℂ Ioo 0 1)) := by
  let S : Set ℂ := Icc (0:ℝ) 3 ×ℂ Ioo 0 1
  have hS : MeasurableSet S := by
    change MeasurableSet ((re ⁻¹' Icc (0:ℝ) 3) ∩ (im ⁻¹' Ioo 0 1))
    exact (measurableSet_Icc.preimage continuous_re.measurable).inter (measurableSet_Ioo.preimage continuous_im.measurable)
  have hRe := continuous_re.comp_continuousOn hg.continuousOn
  have hIm := continuous_im.comp_continuousOn hg.continuousOn
  by_cases ho : ∃ y∈I,3<(g y).re
  · apply unit_of_coordinate hg hS reCLM (fun z=>abs_re_le_norm z) (a:=2)
    intro t ht
    obtain ⟨y,hy,hyt⟩ := hleft t ht.1
    obtain ⟨v,hv,hvt⟩ := ho
    obtain ⟨u,hu,he⟩ := isPreconnected_Ioo.intermediate_value hy hv hRe
      ⟨hyt.le,(show t<(g v).re by linarith [ht.2,hvt]).le⟩
    refine ⟨u,⟨hu,⟨?_,(hm hu).2⟩⟩,he⟩
    change (g u).re∈Icc 0 3
    change (g u).re=t at he
    rw [he]; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · apply unit_of_coordinate hg hS imCLM (fun z=>abs_im_le_norm z) (a:=0)
    intro t ht
    obtain ⟨y,hy,hyt⟩ := hbot t ht.1
    obtain ⟨v,hv,hvt⟩ := htop t (by simpa using ht.2)
    obtain ⟨u,hu,he⟩ := isPreconnected_Ioo.intermediate_value hy hv hIm ⟨hyt.le,hvt.le⟩
    refine ⟨u,⟨hu,⟨⟨(hm hu).1.1.le,?_⟩,(hm hu).2⟩⟩,he⟩
    exact le_of_not_gt (fun h=>ho ⟨u,hu,h⟩)

/-- Thus the family of such actual smooth proper paths has width at
most three, with no requirement that its paths form a measurable
family or embedded rectangle. -/
theorem left_exception_width {B : ℝ} (Γ : Set (Curve I ℂ))
    (hΓ : ∀ γ∈Γ,∃ (g : ℝ→ℂ) (hg : DifferentiableOn ℝ g I),
      γ=smoothCurve g hg.continuousOn ∧ MapsTo g I (Ioo 0 B ×ℂ Ioo 0 1) ∧
      (∀ t>0,∃ y∈I,(g y).im<t) ∧ (∀ t<1,∃ y∈I,t<(g y).im) ∧
      (∀ t>2,∃ y∈I,(g y).re<t)) :
    width volume Γ≤3 := by
  let S : Set ℂ := Icc (0:ℝ) 3 ×ℂ Ioo 0 1
  have hS : MeasurableSet S := by
    change MeasurableSet ((re ⁻¹' Icc (0:ℝ) 3) ∩ (im ⁻¹' Ioo 0 1))
    exact (measurableSet_Icc.preimage continuous_re.measurable).inter (measurableSet_Ioo.preimage continuous_im.measurable)
  have hρ : admissible Γ (flatMetric S) := by
    refine ⟨measurable_one.indicator hS,?_⟩
    intro γ hγ
    obtain ⟨g,hg,rfl,hm,hbot,htop,hleft⟩ := hΓ γ hγ
    exact left_end_trim hg hm hbot htop hleft
  refine (width_le_area (ν:=volume) hρ).trans_eq ?_
  have he : (fun z=>(flatMetric S z)^2)=S.indicator (fun _=>(1:ℝ≥0∞)) := by
    funext z; by_cases h : z∈S <;> simp [flatMetric,h]
  rw [he,lintegral_indicator_const hS,one_mul]
  change volume (Icc (0:ℝ) 3 ×ℂ Ioo 0 1)=3
  rw [GeneralMultibrot.CanonicalIdeal.strip_vol measurableSet_Icc,Real.volume_Icc]
  norm_num

end GeneralMultibrot.RectangularTrimming
