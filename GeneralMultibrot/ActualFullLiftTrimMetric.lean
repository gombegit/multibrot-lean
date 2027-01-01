/-
Private all-degree Multibrot AL8.1. The physical lifted central
rectangle supports an exact flat test density even when the full
untrimmed projected rectangle is noninjective. For every genuine
coordinate curve through the full lifted chart, its physical length
in that central density dominates its flat central-window length.
Repeated exits and reentries retain one physical trimmed sheet.
-/
module
public import GeneralMultibrot.CanonicalActualPulledFlatMetric
public import GeneralMultibrot.ActualUntrimmedRectangleLift
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

@[expose] public section
open Set Filter Topology Metric Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.RectangularTrimming GeneralMultibrot.ParametricWidth
noncomputable section
namespace GeneralMultibrot.ActualFullLiftTrimMetric
set_option maxHeartbeats 1600000

/-- The actual full holo chart L may be noninjective off the trim Z.
A single inverse coordinate Q is used only on the true embedded trim
image. Pointwise Jacobian/velocity comparison is exact whenever the
parameter is in Z, and nonnegative elsewhere. -/
theorem actual_full_lift_trim_support {A Z:Set ℂ}{L:ℂ→ℂ}
    (hA:IsOpen A)(hZ:IsOpen Z)(hZA:Z⊆A)(hL:DifferentiableOn ℂ L A)(hLi:InjOn L Z):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻ z,ρ z^2)=volume Z∧
      (∀z∉L '' Z,ρ z=0)∧
      ∀ {u g:ℝ→ℂ}(ud:DifferentiableOn ℝ u I)(gd:DifferentiableOn ℝ g I)
      (um:MapsTo u I A)(hRel:∀t∈I,g t=L (u t)),
      length (smoothCurve u ud.continuousOn) (flatMetric Z)≤length (smoothCurve g gd.continuousOn) ρ:=by
  let U:=L '' Z
  let Q:=invFunOn L Z
  have hUo:IsOpen U:=TauCeti.isOpen_image_of_differentiableOn_of_injOn hZ (hL.mono hZA) hLi
  have hQd:DifferentiableOn ℂ Q U:=DifferentiableOn.invFunOn (hL.mono hZA) hZ hLi
  have hQleft:∀z∈Z,Q (L z)=z:=fun z hz=>hLi.leftInvOn_invFunOn hz
  have hQright:∀w∈U,L (Q w)=w:=by rintro w ⟨z,hz,rfl⟩;rw [hQleft z hz]
  have hQi:InjOn Q U:=fun w hw v hv he=>by rw [←hQright w hw,←hQright v hv,he]
  have hQsurj:Z⊆Q '' U:=fun z hz=>⟨L z,mem_image_of_mem _ hz,hQleft z hz⟩
  let ρ:=pulledFlatMetric U Z Q
  have hρ:Measurable ρ:=pulledFlatMetric_measurable hUo hZ hQd
  refine ⟨ρ,hρ,actual_pulled_flat_area hUo hZ hQd hQi hQsurj,?_,?_⟩
  · intro z hz;have hzU:z∉U:=hz;simp [ρ,pulledFlatMetric,pulledFlatSupport,hzU]
  · intro u g ud gd um hRel
    have huc:=continuousOn_iff_continuous_restrict.mp ud.continuousOn
    have hgc:=continuousOn_iff_continuous_restrict.mp gd.continuousOn
    have hFlat:Measurable (flatMetric Z):=measurable_one.indicator hZ.measurableSet
    have hgsp:Measurable (fun t:I=>‖deriv g t‖ₑ):=(measurable_deriv g).enorm.comp measurable_subtype_coe
    have husp:Measurable (fun t:I=>‖deriv u t‖ₑ):=(measurable_deriv u).enorm.comp measurable_subtype_coe
    unfold length smoothCurve
    change (∫⁻ t:I,flatMetric Z (u t) ∂(volume.comap Subtype.val).withDensity (fun t=>‖deriv u t‖ₑ))≤
      ∫⁻ t:I,ρ (g t) ∂(volume.comap Subtype.val).withDensity (fun t=>‖deriv g t‖ₑ)
    have huM:Measurable (fun t:I=>flatMetric Z (u t)):=hFlat.comp huc.measurable
    have hgM:Measurable (fun t:I=>ρ (g t)):=hρ.comp hgc.measurable
    rw [lintegral_withDensity_eq_lintegral_mul _ husp huM,
      lintegral_withDensity_eq_lintegral_mul _ hgsp hgM]
    apply lintegral_mono
    intro t
    change ‖deriv u t‖ₑ*flatMetric Z (u t)≤‖deriv g t‖ₑ*ρ (g t)
    by_cases ht:u t∈Z
    · have hgU:g t∈U:=(hRel t t.2).symm ▸ mem_image_of_mem L ht
      have hQu:Q (g t)=u t:=by rw [hRel t t.2,hQleft _ ht]
      have hNear:u=ᶠ[𝓝 (t:ℝ)] Q∘g:=by
        filter_upwards [isOpen_Ioo.mem_nhds t.2,
          (ud.continuousOn.continuousAt (isOpen_Ioo.mem_nhds t.2)).tendsto.eventually (hZ.mem_nhds ht)] with s hs hz
        change u s=Q (g s)
        rw [hRel _ hs,hQleft _ hz]
      have hDeriv:HasDerivAt (Q∘g) (deriv g t*deriv Q (g t)) t:=
        ((hQd.differentiableAt (hUo.mem_nhds hgU)).hasDerivAt.scomp (t:ℝ)
          (gd.differentiableAt (isOpen_Ioo.mem_nhds t.2)).hasDerivAt)
      have hder:deriv u t=deriv g t*deriv Q (g t):=(hDeriv.congr_of_eventuallyEq hNear).deriv
      rw [hder,enorm_mul]
      simp [ρ,pulledFlatMetric,pulledFlatSupport,flatMetric,ht,hgU,hQu,mul_comm]
    · simp [flatMetric,ht]

/-- The physical unit-length conclusion for the true central window,
without requiring injectivity of the full untrimmed rectangle. -/
theorem actual_full_lift_central_unit {B:ℝ}(hB:5<B){L:ℂ→ℂ}
    (hL:DifferentiableOn ℂ L (Ioo (0:ℝ) B ×ℂ Ioo 0 1))
    (hLi:InjOn L (Ioo (1:ℝ) (B-1) ×ℂ Ioo 0 1)):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻ z,ρ z^2)=ENNReal.ofReal (B-2)∧
      (∀z∉L '' (Ioo (1:ℝ) (B-1) ×ℂ Ioo 0 1),ρ z=0)∧
      ∀ {u g:ℝ→ℂ}(ud:DifferentiableOn ℝ u I)(gd:DifferentiableOn ℝ g I)
      (um:MapsTo u I (Ioo (0:ℝ) B ×ℂ Ioo 0 1))(hRel:∀t∈I,g t=L (u t))
      (hbot:∀t>0,∃y∈I,(u y).im<t)(htop:∀t<1,∃y∈I,t<(u y).im)
      (hLend:∀t<2,∃y∈I,t<(u y).re)(hRend:∀t>B-2,∃y∈I,(u y).re<t),
      1≤length (smoothCurve g gd.continuousOn) ρ:=by
  let Z:=Ioo (1:ℝ) (B-1) ×ℂ Ioo 0 1
  have hZA:Z⊆Ioo (0:ℝ) B ×ℂ Ioo 0 1:=by
    intro z hz;exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
  obtain ⟨ρ,hρ,hA,hSupp,hLength⟩:=actual_full_lift_trim_support (isOpen_Ioo.reProdIm isOpen_Ioo)
    (isOpen_Ioo.reProdIm isOpen_Ioo) hZA hL hLi
  refine ⟨ρ,hρ,?_,hSupp,?_⟩
  · rw [hA,GeneralMultibrot.CanonicalIdeal.strip_vol measurableSet_Ioo,Real.volume_Ioo]
    simp only [sub_zero,ENNReal.ofReal_one,mul_one]
    congr 1;ring
  · intro u g ud gd um hRel hbot htop hLend hRend
    exact (actual_central_end_trim hB ud um hbot htop hLend hRend).trans (hLength ud gd um hRel)

end GeneralMultibrot.ActualFullLiftTrimMetric
