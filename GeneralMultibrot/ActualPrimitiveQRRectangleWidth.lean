/- Genuine real smooth QR rectangle comparison. Unlike the
holomorphic noninjective width lemma, the real Jacobian argument
uses the actual injectivity of the universal covering lift. The
κ distortion appears once, not twice. Exact bottom/top approach
of the same normalized rectangular coordinate suffices. -/
module
public import GeneralMultibrot.CanonicalRectangleCrossing
public import GeneralMultibrot.CanonicalQuadCore
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory Metric
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx sq_lintegral_mul_le)
namespace GeneralMultibrot.ActualPrimitiveQRRectangleWidth
set_option maxHeartbeats 3500000
variable {a b κ:ℝ}{G:ℂ→ℂ}
variable (hA:0<a)(hB:0<b)(hκ:0≤κ)
variable (hGc:ContDiffOn ℝ 1 G (Bx a))(hGi:InjOn G (Bx a))
variable (hMap:MapsTo G (Bx a) (Bx b))
variable (hQR:∀z∈Bx a,‖fderiv ℝ G z‖^2≤κ*|(fderiv ℝ G z).det|)
variable (h0:∀x∈Ioo 0 a,Tendsto (fun y:ℝ=>(G ((x:ℂ)+y*I)).im) (𝓝[>] 0) (𝓝 0))
variable (h1:∀x∈Ioo 0 a,Tendsto (fun y:ℝ=>(G ((x:ℂ)+y*I)).im) (𝓝[<] 1) (𝓝 1))
include hGc h0 h1 in
theorem actual_vertical_image_interval(x:ℝ)(hx:x∈Ioo 0 a):
    Ioo (0:ℝ) 1⊆(fun y:ℝ=>(G ((x:ℂ)+y*I)).im) '' Ioo (0:ℝ) 1:=by
  let f:ℝ→ℝ:=fun y=>(G ((x:ℂ)+y*I)).im
  have hf:ContinuousOn f (Ioo 0 1):=continuous_im.comp_continuousOn
    (hGc.continuousOn.comp (by fun_prop) fun y hy=>GeneralMultibrot.CanonicalQuadCore.bx_pt hx hy)
  intro v hv
  have hl:∀ᶠ y in 𝓝[>] (0:ℝ),y∈Ioo (0:ℝ) 1:=
    Ioo_mem_nhdsGT one_pos
  have hr:∀ᶠ y in 𝓝[<] (1:ℝ),y∈Ioo (0:ℝ) 1:=
    Ioo_mem_nhdsLT one_pos
  obtain ⟨l,hl',hfl⟩:=(hl.and ((h0 x hx).eventually (Iio_mem_nhds hv.1))).exists
  obtain ⟨r,hr',hfr⟩:=(hr.and ((h1 x hx).eventually (Ioi_mem_nhds hv.2))).exists
  exact ((isPreconnected_Ioo.image f hf).ordConnected).out ⟨l,hl',rfl⟩ ⟨r,hr',rfl⟩ ⟨hfl.le,hfr.le⟩

include hGc h0 h1 in
theorem actual_QR_vertical_norm(x:ℝ)(hx:x∈Ioo 0 a):
    (1:ℝ≥0∞)≤∫⁻y in Ioo (0:ℝ) 1,‖fderiv ℝ G ((x:ℂ)+y*I)‖ₑ:=by
  let f:ℝ→ℝ:=fun y=>(G ((x:ℂ)+y*I)).im
  let w:ℝ→ℂ:=fun y=>(x:ℂ)+y*I
  let D:ℝ→ℝ:=fun y=>(fderiv ℝ G (w y) I).im
  have hDiff(y:ℝ)(hy:y∈Ioo 0 1):HasDerivAt f (D y) y:=by
    have hw:HasDerivAt w I y:=by
      unfold w
      simpa using (((hasDerivAt_id' y).ofReal_comp.mul_const I).const_add (x:ℂ))
    have hg:=((hGc.differentiableOn (by norm_num)).differentiableAt ((isOpen_Bx a).mem_nhds (GeneralMultibrot.CanonicalQuadCore.bx_pt hx hy))).hasFDerivAt
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hg.comp_hasDerivAt y hw)
  have hImage:=actual_vertical_image_interval hGc h0 h1 x hx
  have hVol:(1:ℝ≥0∞)≤volume (f '' Ioo (0:ℝ) 1):=by
    simpa only[Real.volume_Ioo,sub_zero,ENNReal.ofReal_one] using measure_mono hImage (μ:=volume)
  have hDer:∀y∈Ioo (0:ℝ) 1,HasFDerivWithinAt f (ContinuousLinearMap.toSpanSingleton ℝ (D y)) (Ioo 0 1) y:=
    fun y hy=>(hDiff y hy).hasFDerivAt.hasFDerivWithinAt
  calc
    (1:ℝ≥0∞)≤volume (f '' Ioo (0:ℝ) 1):=hVol
    _≤∫⁻y in Ioo (0:ℝ) 1,ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ (D y)).det|:=
      addHaar_image_le_lintegral_abs_det_fderiv volume measurableSet_Ioo hDer
    _≤∫⁻y in Ioo (0:ℝ) 1,‖fderiv ℝ G (w y)‖ₑ:=by
      apply setLIntegral_mono' measurableSet_Ioo
      intro y hy
      rw [←ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      rw [ContinuousLinearMap.det_toSpanSingleton]
      change |D y|≤‖fderiv ℝ G (w y)‖
      exact (abs_im_le_norm _).trans (by simpa using (fderiv ℝ G (w y)).le_opNorm I)

theorem actual_box_volume(a:ℝ):volume (Bx a)=ENNReal.ofReal a:=by
  have he:Bx a=Complex.measurableEquivRealProd ⁻¹' (Ioo 0 a ×ˢ Ioo 0 1):=by ext z;rfl
  rw [he,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]
  norm_num
theorem actual_box_fubini (a:ℝ){g:ℂ→ℝ≥0∞}(hg:Measurable g):
    (∫⁻z in Bx a,g z)=∫⁻x in Ioo (0:ℝ) a,∫⁻y in Ioo (0:ℝ) 1,g ((x:ℂ)+y*I):=by
  have hB:Bx a=Complex.measurableEquivRealProd ⁻¹' (Ioo 0 a ×ˢ Ioo 0 1):=by ext z;rfl
  have hF:Measurable (fun z:ℝ×ℝ=>g ((z.1:ℂ)+z.2*I)):=hg.comp (by fun_prop)
  have h2:=Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo) (s:=Ioo 0 a ×ˢ Ioo 0 1) hF
  rw [←hB] at h2
  have h3:∀z:ℂ,g ((Complex.measurableEquivRealProd z).1+
      (Complex.measurableEquivRealProd z).2*I)=g z:=fun z=>congrArg g (Complex.re_add_im z)
  simp only [h3] at h2
  rw [h2,Measure.volume_eq_prod,←Measure.prod_restrict,lintegral_prod _ hF.aemeasurable]

include hA hB hκ hGc hGi hMap hQR h0 h1 in
theorem actual_QR_rectangle_width:a≤κ*b:=by
  let Z:=Bx a
  let g:ℂ→ℝ≥0∞:=fun z=>‖fderiv ℝ G z‖ₑ
  have hg:Measurable g:=(measurable_fderiv ℝ G).enorm
  have hZ:IsOpen Z:=isOpen_Bx a
  have hL:ENNReal.ofReal a≤∫⁻z in Z,g z:=by
    rw [actual_box_fubini a hg]
    have h:=setLIntegral_mono' (μ:=volume) measurableSet_Ioo
      (fun x hx=>actual_QR_vertical_norm hGc h0 h1 x hx)
    rw [setLIntegral_const,one_mul,Real.volume_Ioo,sub_zero] at h
    exact h
  let J:ℂ→ℝ≥0∞:=fun z=>ENNReal.ofReal |(fderiv ℝ G z).det|
  have hJac:∫⁻z in Z,J z=volume (G '' Z):=by
    have hd:∀z∈Z,HasFDerivWithinAt G (fderiv ℝ G z) Z z:=fun z hz=>
      ((hGc.differentiableOn (by norm_num)).differentiableAt (hZ.mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt
    exact lintegral_abs_det_fderiv_eq_addHaar_image volume hZ.measurableSet hd hGi
  have hArea:∫⁻z in Z,(g z)^2≤ENNReal.ofReal κ*ENNReal.ofReal b:=by
    calc
      _≤∫⁻z in Z,ENNReal.ofReal κ*J z:=lintegral_mono_ae
        ((ae_restrict_iff' hZ.measurableSet).2 (Eventually.of_forall fun z hz=>by
          simpa only[g,J,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _) 2,←ENNReal.ofReal_mul hκ]
            using ENNReal.ofReal_le_ofReal (hQR z hz)))
      _=ENNReal.ofReal κ*volume (G '' Z):=by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hJac]
      _≤_:=by
        gcongr
        have hVol:volume (Bx b)=ENNReal.ofReal b:=actual_box_volume b
        rw [←hVol]
        exact measure_mono (image_subset_iff.2 hMap)
  have hCS:=sq_lintegral_mul_le (volume.restrict Z) (measurable_const (a:=(1:ℝ≥0∞))) hg
  simp only[one_mul,one_pow,lintegral_const,Measure.restrict_apply_univ] at hCS
  have hV:volume Z=ENNReal.ofReal a:=actual_box_volume a
  rw [hV] at hCS
  have hE:(ENNReal.ofReal a)^2≤ENNReal.ofReal a*(ENNReal.ofReal κ*ENNReal.ofReal b):=
    (pow_le_pow_left' hL 2).trans (hCS.trans (by gcongr))
  rw [←ENNReal.ofReal_pow hA.le,←ENNReal.ofReal_mul hκ,←ENNReal.ofReal_mul hA.le] at hE
  have hR:a^2≤a*(κ*b):=(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hE
  nlinarith
end GeneralMultibrot.ActualPrimitiveQRRectangleWidth
#print axioms GeneralMultibrot.ActualPrimitiveQRRectangleWidth.actual_QR_rectangle_width
