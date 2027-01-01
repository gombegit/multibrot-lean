/- Real QR measured class test with normalized physical area,
same flat rectangular metric and actual endpoint lift lengths.
This restored source awaits revalidation. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoRealLiftLength
public import GeneralMultibrot.ActualPrimitiveAlignedMetricChain
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.PhysicalHolomorphicWidth
open GeneralMultibrot.ActualPrimitiveStripRelativeHeight GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.HolomorphicImmersionArea GeneralMultibrot.LocalPathWidthTransfer
open GeneralMultibrot.ActualPrimitiveAlignedClassMetric GeneralMultibrot.ActualPrimitivePseudoQR
open GeneralMultibrot.ActualPrimitivePseudoRealLiftLength GeneralMultibrot.ActualPrimitivePseudoQRMetricPush
namespace GeneralMultibrot.ActualPrimitivePseudoAlignedMetric
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_marked_class_test_for_QR_immersion {ι:Type}{Y:Set ℂ}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y F P h)(a:Arc P h)(R:Rec a)(G:ℂ→ℂ)
    (hG:ContDiffOn ℝ 1 G (S (h a.e)))
    {Λ:ℝ}(hΛ:0<Λ)
    (hGrad:∀z∈S (h a.e),∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt G (E:ℂ→L[ℝ]ℂ) z∧QR Λ (E:ℂ→L[ℝ]ℂ))
    {δ₁ δ₂:ℝ}(hδ:δ₁+δ₂<1):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal (a.wid/(1-δ₁-δ₂)^2)∧
      ∀(c d:ℝ)(w f v:ℝ→ℂ),c≤d→ContinuousOn w (Icc c d)→(∀u∈Icc c d,w u∈S (h a.e))→
        (∀u∈Icc c d,G (w u)=f u)→(∀u∈Ioo c d,HasDerivAt f (v u) u)→
        ((w c).im/h a.e≤δ₁∧(a.T (w d)).im/h a.f≤δ₂∨
           (a.T (w c)).im/h a.f≤δ₂∧(w d).im/h a.e≤δ₁)→
        1≤∫⁻u in Ioo c d,ρ (f u)*ENNReal.ofReal ‖v u‖:=by
  let s:ℝ:=1/(1-δ₁-δ₂)
  have hs:0<s:=by dsimp [s];exact div_pos one_pos (by linarith)
  let U:=S (h a.e)
  have hU:IsOpen U:=isOpen_S _
  haveI:PolishSpace U:=hU.polishSpace
  let r:U→ℝ≥0∞:=fun z=>ENNReal.ofReal (s*‖deriv R.Ψ z‖)
  have hr:Measurable r:=(((measurable_deriv R.Ψ).norm.const_mul s).ennreal_ofReal).comp measurable_subtype_coe
  have hP:DifferentiableOn ℝ G U:=hG.differentiableOn (by norm_num)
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
    have h := (hG.contDiffAt (hU.mem_nhds z.2)).hasStrictFDerivAt hE (by norm_num)
    let V := (h.toOpenPartialHomeomorph G).source
    have hV:V∈𝓝 (z:ℂ):=(h.toOpenPartialHomeomorph G).open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source
    refine ⟨Subtype.val⁻¹'V,continuous_subtype_val.continuousAt.preimage_mem_nhds hV,?_⟩
    intro x hx y hy he
    exact Subtype.ext ((h.toOpenPartialHomeomorph G).injOn hx hy he)
  obtain ⟨ρ,hρ,hA,hPoint⟩:=actual_explicit_QR_metric_push hU hP hp hli hΛ hne r hr
  refine ⟨ρ,hρ,?_,?_⟩
  · rw [hA]
    change (∫⁻ z:U,ENNReal.ofReal (s*‖deriv R.Ψ z‖)^2 ∂volume.comap Subtype.val)≤_
    rw [lintegral_subtype_comap hU.measurableSet (fun z=>ENNReal.ofReal (s*‖deriv R.Ψ z‖)^2)]
    refine (flat_area hs.le R.q).trans (le_of_eq ?_)
    rw [R.wid]
    congr 1
    dsimp [s]
    field_simp
  · intro c d w f v hcd hwc hwS he hf hEnds
    have hL:=actual_real_lift_length hU hG R.q.d' hΛ hGrad hcd hs.le hwc hwS he hf
      (ρ:=ρ) (fun z hz=>by simpa only[r] using hPoint ⟨z,hz⟩)
    have hlo:∀z∈S (h a.e),z.im/h a.e≤δ₁→(R.Ψ z).im≤δ₁:=fun z hz he=>(actual_quad_relative_height H a R).1 z hz |>.trans he
    have hhi:∀z∈S (h a.e),(a.T z).im/h a.f≤δ₂→1-δ₂≤(R.Ψ z).im:=fun z hz he=>by
      have h':= (actual_quad_relative_height H a R).2 z hz;linarith
    have hc:=hwS c ⟨le_rfl,hcd⟩
    have hd:=hwS d ⟨hcd,le_rfl⟩
    have hDiff:1-δ₁-δ₂≤|(R.Ψ (w d)).im-(R.Ψ (w c)).im|:=by
      rcases hEnds with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · have h₁':=hlo _ hc h₁;have h₂':=hhi _ hd h₂
        exact (by linarith : 1-δ₁-δ₂≤(R.Ψ (w d)).im-(R.Ψ (w c)).im).trans (le_abs_self _)
      · have h₁':=hhi _ hc h₁;have h₂':=hlo _ hd h₂
        exact (by linarith : 1-δ₁-δ₂≤-((R.Ψ (w d)).im-(R.Ψ (w c)).im)).trans (neg_le_abs _)
    have hOne:1≤ENNReal.ofReal (s*|(R.Ψ (w d)).im-(R.Ψ (w c)).im|):=by
      have hβ:0<1-δ₁-δ₂:=by linarith
      rw [←ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      dsimp [s]
      rw [one_div,mul_comm,←div_eq_mul_inv,le_div_iff₀ hβ,one_mul]
      exact hDiff
    exact hOne.trans hL

end GeneralMultibrot.ActualPrimitivePseudoAlignedMetric
