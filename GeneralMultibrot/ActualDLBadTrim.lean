/-
Private general-degree Multibrot. Width-six bound on all actual
marked near arcs that enter the five-unit bad corner window.
This is stronger than counting bad endpoint arcs separately.
-/
module
public import GeneralMultibrot.ActualDLOrderedStrip
public import GeneralMultibrot.ActualDLFarDyadic
public import GeneralMultibrot.CanonicalActualPhysicalSideWidth

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.CanonicalIdeal (smoothCurve_eqOn strip_vol ev_lo ev_hi)
open GeneralMultibrot.ActualDLOrderedStrip
noncomputable section
namespace GeneralMultibrot.ActualDLBadTrim
set_option maxHeartbeats 1800000
abbrev Ipar:=Ioo (0:ℝ) 1

/-- Genuine flat left-six window test. If a height-crossing path
touches Re≤5, it either crosses the full height inside the
window, or traverses its whole final unit horizontal margin. -/
theorem actual_left_six_length {K:ℝ}{g:ℝ→ℂ}
    (gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar (Bx K))
    (hLo:∀t>0,∃s∈Ipar,(g s).im<t)(hHi:∀t<1,∃s∈Ipar,t<(g s).im)
    (hHit:∃s∈Ipar,(g s).re≤5):
    1≤length (smoothCurve g gd.continuousOn) (flatMetric (Icc (0:ℝ) 6 ×ℂ Ioo (0:ℝ) 1)):=by
  let Z:Set ℂ:=Icc (0:ℝ) 6 ×ℂ Ioo (0:ℝ) 1
  have hZ:MeasurableSet Z:=by
    change MeasurableSet ((re ⁻¹' Icc (0:ℝ) 6)∩(im ⁻¹' Ioo (0:ℝ) 1))
    exact (measurableSet_Icc.preimage continuous_re.measurable).inter (measurableSet_Ioo.preimage continuous_im.measurable)
  have hRe:=continuous_re.comp_continuousOn gd.continuousOn
  have hIm:=continuous_im.comp_continuousOn gd.continuousOn
  by_cases hOut:∃s∈Ipar,6<(g s).re
  · apply unit_of_coordinate gd hZ reCLM abs_re_le_norm (a:=5)
    intro t ht
    obtain ⟨a,ha,ha'⟩:=hHit
    obtain ⟨b,hb,hb'⟩:=hOut
    obtain ⟨s,hs,he⟩:=isPreconnected_Ioo.intermediate_value ha hb hRe
      ⟨ha'.trans ht.1.le,by change t≤(g b).re;linarith [ht.2]⟩
    refine ⟨s,⟨hs,⟨?_,(gm hs).2⟩⟩,he⟩
    change (g s).re∈Icc 0 6
    change (g s).re=t at he;rw [he]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · apply unit_of_coordinate gd hZ imCLM abs_im_le_norm (a:=0)
    intro t ht
    obtain ⟨a,ha,ha'⟩:=hLo t ht.1
    obtain ⟨b,hb,hb'⟩:=hHi t (by simpa using ht.2)
    obtain ⟨s,hs,he⟩:=isPreconnected_Ioo.intermediate_value ha hb hIm ⟨ha'.le,hb'.le⟩
    exact ⟨s,⟨hs,⟨⟨(gm hs).1.1.le,le_of_not_gt (fun h=>hOut ⟨s,hs,h⟩)⟩,(gm hs).2⟩⟩,he⟩

/-- The physical near-arc family touching Re≤5 in its actual
chosen marked rectangle has width at most six. -/
theorem actual_bad_near_trim_width {h u v K:ℝ}{Q q P:ℂ→ℂ}{X Y:ℝ→ℝ}
    (H:WaveRect h u v K Q q X Y)(Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)
    (Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar (S h)),
      γ=smoothCurve (P ∘ g) (Pd.continuousOn.comp gd.continuousOn gm)∧
      (∃x∈Ioo (v-1) u,Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))∧
      (∃y∈Ioo v (u+1),Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ)))∧
      (∃t∈Ipar,(Q (g t)).re≤5)):
    width volume Γ≤6:=by
  let U:=Bx K
  let Z:=Icc (0:ℝ) 6 ×ℂ Ioo (0:ℝ) 1
  have hU:IsOpen U:=isOpen_Bx K
  letI:PolishSpace U:=hU.polishSpace
  have hZ:MeasurableSet Z:=by
    change MeasurableSet ((re ⁻¹' Icc (0:ℝ) 6)∩(im ⁻¹' Ioo (0:ℝ) 1))
    exact (measurableSet_Icc.preimage continuous_re.measurable).inter (measurableSet_Ioo.preimage continuous_im.measurable)
  let A:=P ∘ q
  have Ad:DifferentiableOn ℂ A U:=Pd.comp H.rect.qd H.rect.qm
  have qi:InjOn q U:=fun z hz w hw he=>by rw [←H.rect.right z hz,he,H.rect.right w hw]
  have An:∀z∈U,deriv A z≠0:=by
    intro z hz
    rw [show deriv A z=deriv P (q z)*deriv q z from
      ((Pd.differentiableAt ((isOpen_S h).mem_nhds (H.rect.qm hz))).hasDerivAt.comp z
        (H.rect.qd.differentiableAt (hU.mem_nhds hz)).hasDerivAt).deriv]
    exact mul_ne_zero (Pn _ (H.rect.qm hz)) (TauCeti.deriv_ne_zero_of_injOn H.rect.qd hU qi hz)
  refine (actual_smooth_overflow_window hU hZ Ad An Γ ?_).trans_eq ?_
  · intro γ hγ
    obtain ⟨g,gd,gm,he,⟨x,hx,h0⟩,⟨y,hy,h1⟩,hHit⟩:=hΓ γ hγ
    let w:=Q ∘ g
    have wd:DifferentiableOn ℝ w Ipar:=(H.rect.Qd.restrictScalars ℝ).comp gd gm
    have wm:MapsTo w Ipar U:=H.rect.Qm.comp gm
    have hEq:EqOn (P ∘ g) (A ∘ w) Ipar:=fun t ht=>by
      change P (g t)=P (q (Q (g t)));rw [H.rect.inv _ (gm ht)]
    have hLo:=(H.low _ hx).comp (tendsto_nhdsWithin_iff.mpr
      ⟨h0,(show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ipar from Ioo_mem_nhdsGT one_pos).mono (fun t ht=>gm ht)⟩)
    have hHi:=(H.high _ hy).comp (tendsto_nhdsWithin_iff.mpr
      ⟨h1,(show ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ipar from Ioo_mem_nhdsLT one_pos).mono (fun t ht=>gm ht)⟩)
    refine ⟨w,wd,wm,he.trans (smoothCurve_eqOn hEq),?_⟩
    exact actual_left_six_length wd wm (ev_lo hLo).1 (ev_hi hHi).2 hHit
  change volume (Icc (0:ℝ) 6 ×ℂ Ioo (0:ℝ) 1)=_
  rw [strip_vol measurableSet_Icc,Real.volume_Icc];norm_num

end GeneralMultibrot.ActualDLBadTrim
