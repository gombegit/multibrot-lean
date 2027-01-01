/- True real QR metric on a periodic physical end. One Borel
fundamental band is pushed through the actual smooth immersion;
every translate (including the seam) is controlled pointwise by
the same metric. No holomorphicity of the actual corrected lift. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoQRMetricPush
public import GeneralMultibrot.ActualPrimitivePseudoAlignedMetric
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePseudoQRMetricPush
open GeneralMultibrot.HolomorphicImmersionArea GeneralMultibrot.LocalPathWidthTransfer
namespace GeneralMultibrot.ActualPrimitivePeriodicQRMetric
set_option autoImplicit false
set_option maxHeartbeats 3800000

def fundamental (k m:ℝ):Set ℂ:={z∈S k|0≤z.re∧z.re<m}

theorem actual_periodic_real_QR_metric {k m Λ:ℝ}(hk:0<k)(hm:0<m)(hΛ:0<Λ)
    {G:ℂ→ℂ}(hGc:ContDiffOn ℝ 1 G (S k))
    (hGrad:∀z∈S k,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt G (E:ℂ→L[ℝ]ℂ) z∧QR Λ (E:ℂ→L[ℝ]ℂ))
    (hPer:∀z∈S k,∀n:ℤ,G (z+(n:ℂ)*(m:ℂ))=G z)
    (r:ℂ→ℝ≥0∞)(hr:Measurable r)(hrPer:∀z∈S k,∀n:ℤ,r (z+(n:ℂ)*(m:ℂ))=r z):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
      (∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))=∫⁻z in fundamental k m,r z^2∧
      ∀z∈S k,r z≤ρ (G z)*realScale Λ G z:=by
  let U:=S k
  have hU:IsOpen U:=isOpen_S _
  haveI:PolishSpace U:=hU.polishSpace
  have hP:DifferentiableOn ℝ G U:=hGc.differentiableOn (by norm_num)
  have hp:Continuous (fun z:U=>G z):=continuousOn_iff_continuous_restrict.1 hP.continuousOn
  have hne:∀z∈U,(fderiv ℝ G z).det≠0:=by
    intro z hz
    obtain ⟨E,hE,_⟩:=hGrad z hz
    rw[hE.fderiv]
    have hC:(E:ℂ→L[ℝ]ℂ).comp (E.symm:ℂ→L[ℝ]ℂ)=ContinuousLinearMap.id ℝ ℂ:=by ext w;exact E.apply_symm_apply w
    have hD:(E:ℂ→L[ℝ]ℂ).det*(E.symm:ℂ→L[ℝ]ℂ).det=1:=by
      calc
        _=((E:ℂ→L[ℝ]ℂ).comp (E.symm:ℂ→L[ℝ]ℂ)).det:=by simp[ContinuousLinearMap.det,ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp]
        _=1:=by rw[hC];simp[ContinuousLinearMap.det]
    intro he
    rw[he,zero_mul] at hD
    norm_num at hD
  have hli:locallyInjective (fun z:U=>G z):=by
    intro z
    obtain ⟨E,hE,_⟩:=hGrad z z.2
    have h := (hGc.contDiffAt (hU.mem_nhds z.2)).hasStrictFDerivAt hE (by norm_num)
    let V := (h.toOpenPartialHomeomorph G).source
    have hV:V∈𝓝 (z:ℂ):=(h.toOpenPartialHomeomorph G).open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source
    refine ⟨Subtype.val⁻¹'V,continuous_subtype_val.continuousAt.preimage_mem_nhds hV,?_⟩
    intro x hx y hy he
    exact Subtype.ext ((h.toOpenPartialHomeomorph G).injOn hx hy he)
  let B:=fundamental k m
  have hB:MeasurableSet B:=hU.measurableSet.inter (measurable_re measurableSet_Ici |>.inter (measurable_re measurableSet_Iio))
  let s:U→ℝ≥0∞:=fun z=>B.indicator r z
  have hs:Measurable s:=(hr.indicator hB).comp measurable_subtype_coe
  obtain ⟨ρ,hρ,hA,hL⟩:=actual_explicit_QR_metric_push hU hP hp hli hΛ hne s hs
  refine ⟨ρ,hρ,?_,?_⟩
  · rw[hA]
    change ∫⁻z:U,(B.indicator r z)^2 ∂volume.comap Subtype.val=_
    rw[lintegral_subtype_comap hU.measurableSet (fun z:ℂ=>(B.indicator r z)^2)]
    have hEq:(fun z:ℂ=>(B.indicator r z)^2)=B.indicator (fun z=>r z^2):=by
      funext z;by_cases hz:z∈B <;> simp[hz]
    rw[hEq,lintegral_indicator hB,Measure.restrict_restrict hB,inter_eq_left.2 (show B⊆U from fun _ hz=>hz.1)]
  · intro z hz
    let n:ℤ:=-⌊z.re/m⌋
    let w:=z+(n:ℂ)*(m:ℂ)
    have hw: w∈U:=by
      change 0<w.im∧w.im<k
      simpa[w,S] using hz
    have hwRe:w.re=z.re-(⌊z.re/m⌋:ℝ)*m:=by simp[w,n,sub_eq_add_neg,neg_mul]
    have hwB:w∈B:=by
      refine ⟨hw,?_⟩
      rw[hwRe]
      have hF:=Int.floor_le (z.re/m)
      have hF1:=Int.lt_floor_add_one (z.re/m)
      have hLo:((⌊z.re/m⌋:ℤ):ℝ)*m≤z.re:=(le_div_iff₀ hm).1 hF
      have hHi:z.re<((⌊z.re/m⌋:ℝ)+1)*m:=(div_lt_iff₀ hm).1 hF1
      constructor <;> linarith
    have hShift:DifferentiableAt ℝ (fun u:ℂ=>u+(n:ℂ)*(m:ℂ)) z:=by fun_prop
    have hEv:G∘(fun u:ℂ=>u+(n:ℂ)*(m:ℂ))=ᶠ[𝓝 z]G:=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun u hu=>hPer u hu n)
    have hDer:fderiv ℝ G w=fderiv ℝ G z:=by
      have he:=hEv.fderiv_eq (𝕜:=ℝ)
      rw[fderiv_comp z (hP.differentiableAt (hU.mem_nhds hw)) hShift] at he
      have hI:fderiv ℝ (fun u:ℂ=>u+(n:ℂ)*(m:ℂ)) z=ContinuousLinearMap.id ℝ ℂ:=by
        exact ((hasFDerivAt_id (𝕜:=ℝ) z).add_const _).fderiv
      rw[hI,ContinuousLinearMap.comp_id] at he
      exact he
    have hwG:G w=G z:=hPer z hz n
    have hwr:r w=r z:=hrPer z hz n
    have hScale:realScale Λ G w=realScale Λ G z:=by rw[realScale,realScale,hDer]
    have h:=hL ⟨w,hw⟩
    change B.indicator r w≤ρ (G w)*realScale Λ G w at h
    rwa[indicator_of_mem hwB,hwG,hwr,hScale] at h

/-- Pointwise true real-speed comparison: the same density acts on
any actual smooth marked path lifted to the periodic strip. -/
theorem actual_real_QR_speed_domination {G:ℂ→ℂ}{z u v:ℂ}
    {Λ:ℝ}(hΛ:0<Λ){E:ℂ≃L[ℝ]ℂ}
    (hE:HasFDerivAt G (E:ℂ→L[ℝ]ℂ) z)(hQR:QR Λ (E:ℂ→L[ℝ]ℂ))
    (hV:v=E u){r ρ:ℝ≥0∞}(hR:r≤ρ*realScale Λ G z):
    r*‖u‖ₑ≤ρ*‖v‖ₑ:=by
  have hN:‖u‖≤‖(E.symm:ℂ→L[ℝ]ℂ)‖*‖v‖:=by
    rw[show u=E.symm v by rw[hV,E.symm_apply_apply]]
    exact (E.symm:ℂ→L[ℝ]ℂ).le_opNorm _
  have hN':‖u‖ₑ≤‖(E.symm:ℂ→L[ℝ]ℂ)‖ₑ*‖v‖ₑ:=by
    rw[←ofReal_norm,←ofReal_norm,←ofReal_norm,←ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hN
  have hScale:realScale Λ G z*‖(E.symm:ℂ→L[ℝ]ℂ)‖ₑ≤1:=by
    rw[realScale,hE.fderiv,←ofReal_norm,←ENNReal.ofReal_mul (Real.sqrt_nonneg _),←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (actual_inverse_QR_scale hΛ E hQR)
  calc
    _≤(ρ*realScale Λ G z)*(‖(E.symm:ℂ→L[ℝ]ℂ)‖ₑ*‖v‖ₑ):=mul_le_mul' hR hN'
    _=ρ*(realScale Λ G z*‖(E.symm:ℂ→L[ℝ]ℂ)‖ₑ)*‖v‖ₑ:=by ac_rfl
    _≤ρ*1*‖v‖ₑ:=by gcongr
    _=_:=by rw[mul_one]
end GeneralMultibrot.ActualPrimitivePeriodicQRMetric
