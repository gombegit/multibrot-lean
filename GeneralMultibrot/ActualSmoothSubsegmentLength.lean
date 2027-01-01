/- Exact metric arclength on an arbitrary actual affine subinterval
of a smooth physical path. The result is change-of-variables for true
Lebesgue length, valid for arbitrary measurable physical metrics.
-/
module
public import GeneralMultibrot.ActualTransverseChartMetric

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ActualMeasuredVerticalWidth
namespace GeneralMultibrot.ActualSmoothSubsegmentLength
set_option maxHeartbeats 7000000

/-- Genuine speed measure of a smooth physical path, in real-time
Lebesgue integral form. -/
theorem actual_smooth_length_integral {g:ℝ→ℂ} (gd:DifferentiableOn ℝ g Ipar)
    {ρ:ℂ→ℝ≥0∞} (hρ:Measurable ρ):
    length (smoothCurve g gd.continuousOn) ρ=∫⁻t in Ipar,‖deriv g t‖ₑ*ρ (g t):=by
  have hG:Measurable (fun t:Ipar=>g t):=(continuousOn_iff_continuous_restrict.1 gd.continuousOn).measurable
  have hM:Measurable (fun t:Ipar=>ρ (g t)):=hρ.comp hG
  have hD:Measurable (fun t:Ipar=>‖deriv g t‖ₑ):=(measurable_deriv g).eNorm.comp measurable_subtype_coe
  change (∫⁻t:Ipar,ρ (g t) ∂((volume.comap (Subtype.val:Ipar→ℝ)).withDensity fun t=>‖deriv g t‖ₑ))=_
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hM]
  change (∫⁻t:Ipar,‖deriv g t‖ₑ*ρ (g t) ∂volume.comap Subtype.val)=_
  exact lintegral_subtype_comap (show MeasurableSet Ipar from measurableSet_Ioo) (fun t:ℝ=>‖deriv g t‖ₑ*ρ (g t))

/-- A normalized affine interval parametrization maps its complete
open parameter interval bijectively onto the true segment. -/
theorem actual_affine_interval_image {p q:ℝ} (hpq:p<q):
    (fun t:ℝ=>p+t*(q-p)) '' Ipar=Ioo p q:=by
  ext y;constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨by nlinarith [mul_pos ht.1 (sub_pos.mpr hpq)],by nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hpq)]⟩
  · intro hy
    let t:=(y-p)/(q-p)
    have ht:t∈Ipar:=⟨div_pos (sub_pos.mpr hy.1) (sub_pos.mpr hpq),(div_lt_one (sub_pos.mpr hpq)).2 (by linarith [hy.2])⟩
    exact ⟨t,ht,by dsimp [t];rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hpq.ne')];ring⟩

/-- Exact true path metric length after actual affine subsegment
restriction. The interval endpoints need not be interior to the
original parameter; open segments still have the actual derivatives. -/
theorem actual_smooth_subsegment_length {g:ℝ→ℂ} (gd:DifferentiableOn ℝ g Ipar)
    {p q:ℝ} (hp:0≤p) (hpq:p<q) (hq:q≤1)
    {ρ:ℂ→ℝ≥0∞} (hρ:Measurable ρ):
    ∃sd:DifferentiableOn ℝ (fun t:ℝ=>g (p+t*(q-p))) Ipar,
      length (smoothCurve (fun t:ℝ=>g (p+t*(q-p))) sd.continuousOn) ρ=
        ∫⁻t in Ioo p q,‖deriv g t‖ₑ*ρ (g t):=by
  let a:=q-p
  have ha:0<a:=sub_pos.mpr hpq
  let τ:ℝ→ℝ:=fun t=>p+t*a
  have hImg:τ '' Ipar=Ioo p q:=actual_affine_interval_image hpq
  have hMaps:MapsTo τ Ipar Ipar:=by
    intro t ht
    have hMem:τ t∈Ioo p q:=hImg ▸ mem_image_of_mem τ ht
    exact ⟨hp.trans_lt hMem.1,hMem.2.trans_le hq⟩
  have τd:Differentiable ℝ τ:=by unfold τ;fun_prop
  have sd:DifferentiableOn ℝ (g∘τ) Ipar:=gd.comp τd.differentiableOn hMaps
  refine ⟨sd,?_⟩
  change length (smoothCurve (g∘τ) sd.continuousOn) ρ=∫⁻t in Ioo p q,‖deriv g t‖ₑ*ρ (g t)
  rw [actual_smooth_length_integral sd hρ]
  have hτder(t:ℝ):HasDerivAt τ a t:=by
    convert (hasDerivAt_const t p).add ((hasDerivAt_id' t).mul_const a) using 1
    <;> first | rfl | simp [Pi.add_apply]
  have hComp(t:ℝ)(ht:t∈Ipar):deriv (g∘τ) t=a•deriv g (τ t):=
    ((gd.differentiableAt (isOpen_Ioo.mem_nhds (hMaps ht))).hasDerivAt.scomp t (hτder t)).deriv
  have hInj:InjOn τ Ipar:=by
    intro x hx y hy he
    change p+x*a=p+y*a at he
    exact mul_right_cancel₀ ha.ne' (add_left_cancel he)
  have hF:∀t∈Ipar,HasFDerivWithinAt τ (ContinuousLinearMap.toSpanSingleton ℝ a) Ipar t:=fun t _=>(hτder t).hasFDerivAt.hasFDerivWithinAt
  have hChange:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_Ioo hF hInj
    (fun t:ℝ=>‖deriv g t‖ₑ*ρ (g t))
  rw [hImg] at hChange
  rw [hChange]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change ‖deriv (g∘τ) t‖ₑ*ρ (g (τ t))=ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ a).det| * (‖deriv g (τ t)‖ₑ*ρ (g (τ t)))
  rw [hComp t ht,ContinuousLinearMap.det_toSpanSingleton,abs_of_pos ha,←ofReal_norm,norm_smul,Real.norm_of_nonneg ha.le,
    ENNReal.ofReal_mul ha.le,ofReal_norm,mul_assoc]

/-- Every actual normalized smooth subsegment has metric length at
most the full proper physical curve for every measurable metric. -/
theorem actual_smooth_subsegment_overflows {g:ℝ→ℂ} (gd:DifferentiableOn ℝ g Ipar)
    {p q:ℝ} (hp:0≤p) (hpq:p<q) (hq:q≤1)
    {ρ:ℂ→ℝ≥0∞} (hρ:Measurable ρ):
    ∃sd:DifferentiableOn ℝ (fun t:ℝ=>g (p+t*(q-p))) Ipar,
      length (smoothCurve (fun t:ℝ=>g (p+t*(q-p))) sd.continuousOn) ρ≤length (smoothCurve g gd.continuousOn) ρ:=by
  obtain ⟨sd,hLen⟩:=actual_smooth_subsegment_length gd hp hpq hq hρ
  refine ⟨sd,?_⟩
  rw [hLen,actual_smooth_length_integral gd hρ]
  exact lintegral_mono' (Measure.restrict_mono (show Ioo p q⊆Ipar from fun t ht=>⟨hp.trans_lt ht.1,ht.2.trans_le hq⟩) le_rfl) le_rfl


/-- Reverse affine physical subsegments, with the same metric area
length. The orientation reversal changes no metric length. -/
theorem actual_smooth_reverse_subsegment_overflows {g:ℝ→ℂ} (gd:DifferentiableOn ℝ g Ipar)
    {p q:ℝ} (hp:0≤p) (hpq:p<q) (hq:q≤1)
    {ρ:ℂ→ℝ≥0∞} (hρ:Measurable ρ):
    ∃sd:DifferentiableOn ℝ (fun t:ℝ=>g (q+t*(p-q))) Ipar,
      length (smoothCurve (fun t:ℝ=>g (q+t*(p-q))) sd.continuousOn) ρ≤length (smoothCurve g gd.continuousOn) ρ:=by
  let a:=p-q
  have ha:a<0:=sub_neg.mpr hpq
  let τ:ℝ→ℝ:=fun t=>q+t*a
  have hImg:τ '' Ipar=Ioo p q:=by
    ext y;constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨by nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hpq)],by nlinarith [mul_pos ht.1 (sub_pos.mpr hpq)]⟩
    · intro hy
      let t:=(q-y)/(q-p)
      have ht:t∈Ipar:=⟨div_pos (sub_pos.mpr hy.2) (sub_pos.mpr hpq),(div_lt_one (sub_pos.mpr hpq)).2 (by linarith [hy.1])⟩
      refine ⟨t,ht,?_⟩
      dsimp [t,τ,a]
      field_simp [sub_ne_zero.mpr hpq.ne'];ring
  have hMaps:MapsTo τ Ipar Ipar:=by
    intro t ht
    have hMem:τ t∈Ioo p q:=hImg ▸ mem_image_of_mem τ ht
    exact ⟨hp.trans_lt hMem.1,hMem.2.trans_le hq⟩
  have τd:Differentiable ℝ τ:=by unfold τ;fun_prop
  have sd:DifferentiableOn ℝ (g∘τ) Ipar:=gd.comp τd.differentiableOn hMaps
  refine ⟨sd,?_⟩
  change length (smoothCurve (g∘τ) sd.continuousOn) ρ≤length (smoothCurve g gd.continuousOn) ρ
  rw [actual_smooth_length_integral sd hρ,actual_smooth_length_integral gd hρ]
  have hτder(t:ℝ):HasDerivAt τ a t:=by
    convert (hasDerivAt_const t q).add ((hasDerivAt_id' t).mul_const a) using 1
    <;> first | rfl | simp [Pi.add_apply]
  have hComp(t:ℝ)(ht:t∈Ipar):deriv (g∘τ) t=a•deriv g (τ t):=
    ((gd.differentiableAt (isOpen_Ioo.mem_nhds (hMaps ht))).hasDerivAt.scomp t (hτder t)).deriv
  have hInj:InjOn τ Ipar:=by
    intro x hx y hy he
    change q+x*a=q+y*a at he
    exact mul_right_cancel₀ ha.ne (add_left_cancel he)
  have hF:∀t∈Ipar,HasFDerivWithinAt τ (ContinuousLinearMap.toSpanSingleton ℝ a) Ipar t:=fun t _=>(hτder t).hasFDerivAt.hasFDerivWithinAt
  have hChange:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_Ioo hF hInj
    (fun t:ℝ=>‖deriv g t‖ₑ*ρ (g t))
  rw [hImg] at hChange
  have hLen:(∫⁻t in Ipar,‖deriv (g∘τ) t‖ₑ*ρ (g (τ t)))=∫⁻t in Ioo p q,‖deriv g t‖ₑ*ρ (g t):=by
    rw [hChange]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change ‖deriv (g∘τ) t‖ₑ*ρ (g (τ t))=ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ a).det| * (‖deriv g (τ t)‖ₑ*ρ (g (τ t)))
    rw [hComp t ht,ContinuousLinearMap.det_toSpanSingleton,←ofReal_norm,norm_smul,Real.norm_eq_abs,
      ENNReal.ofReal_mul (abs_nonneg a),ofReal_norm,mul_assoc]
  exact hLen.le.trans (lintegral_mono' (Measure.restrict_mono (show Ioo p q⊆Ipar from fun t ht=>⟨hp.trans_lt ht.1,ht.2.trans_le hq⟩) le_rfl) le_rfl)

end GeneralMultibrot.ActualSmoothSubsegmentLength
