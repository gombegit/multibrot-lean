/- SPDX-License-Identifier: Apache-2.0
 Consolidated degree-neutral actual relative-height and physical whole-class metric from pinned Kurik SurfaceTrimA, AlignWeightA/B. -/
module
public import GeneralMultibrot.ActualPrimitiveStripRelativeHeight
public import GeneralMultibrot.CanonicalQuadIntegralD
public import GeneralMultibrot.ActualPrimitivePeripheralMetricChain
public import GeneralMultibrot.SmoothPhysicalOverflow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
@[expose] public section
/- Exact original draft and SHA provenance archived: ActualPrimitiveAlignedClassMetric.lean -/
section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal Classical
noncomputable section
namespace GeneralMultibrot.ActualPrimitiveAlignedClassMetric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.PhysicalHolomorphicWidth
open GeneralMultibrot.ActualPrimitiveExplicitMetricPush GeneralMultibrot.ActualPrimitiveStripRelativeHeight
open GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.HolomorphicImmersionArea GeneralMultibrot.LocalPathWidthTransfer
set_option maxHeartbeats 4000000
/-! ## 2. Lengths -/

/-- **The fundamental theorem of calculus off a countable set**, as a lower bound for a length: if `x` is continuous on `[c, d]` and has a derivative bounded by `g`
off a countable set, then `x d - x c ≤ ∫ g`. -/
theorem sub_le_lintegral {c d : ℝ} (hcd : c ≤ d) {x x' : ℝ → ℝ} {E : Set ℝ} (hE : E.Countable) (hc : ContinuousOn x (Icc c d))
    (hd : ∀ y ∈ Ioo c d \ E, HasDerivAt x (x' y) y) {g : ℝ → ℝ≥0∞} (hxg : ∀ y ∈ Ioo c d \ E, ENNReal.ofReal |x' y| ≤ g y) :
    ENNReal.ofReal (x d - x c) ≤ ∫⁻ y in Ioo c d, g y := by
  classical
  by_cases hfin : ∫⁻ y in Ioo c d, g y = ⊤
  · rw [hfin]; exact le_top
  -- replace `x'` by `deriv x` off `E`, a measurable function
  set f' : ℝ → ℝ := fun y => if y ∈ E then 0 else deriv x y with hf'
  have hf'm : Measurable f' := Measurable.ite hE.measurableSet measurable_const (measurable_deriv x)
  have he : ∀ y ∈ Ioo c d \ E, f' y = x' y := fun y hy => by rw [hf']; simp only [hy.2, ite_false, (hd y hy).deriv]
  have hd' : ∀ y ∈ Ioo c d \ E, HasDerivAt x (f' y) y := fun y hy => by rw [he y hy]; exact hd y hy
  have hEn : volume E = 0 := hE.measure_zero volume
  have hb : ∀ᵐ y ∂(volume.restrict (Ioo c d)), ENNReal.ofReal |f' y| ≤ g y := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hEn] with y hyE hy
    rw [he y ⟨hy, hyE⟩]; exact hxg y ⟨hy, hyE⟩
  have hgi : ∫⁻ y in Ioo c d, ENNReal.ofReal ‖f' y‖ < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.2 hfin)
    filter_upwards [hb] with y hy using by simpa [Real.norm_eq_abs] using hy
  have hint : IntegrableOn f' (Ioo c d) := ⟨hf'm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_norm]; exact hgi⟩
  have hII : IntervalIntegrable f' volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd]; exact hint
  have h1 := integral_eq_of_hasDerivAt_off_countable_of_le x f' hcd hE hc hd' hII
  rw [← h1, intervalIntegral.integral_of_le hcd, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  calc ENNReal.ofReal (∫ y in Ioo c d, f' y) ≤ ENNReal.ofReal (∫ y in Ioo c d, |f' y|) :=
        ENNReal.ofReal_le_ofReal (integral_mono hint hint.abs fun y => le_abs_self _)
    _ = ∫⁻ y in Ioo c d, ENNReal.ofReal |f' y| := ofReal_integral_eq_lintegral_ofReal hint.abs (Eventually.of_forall fun y => abs_nonneg _)
    _ ≤ _ := lintegral_mono_ae hb

/-! ## 1. Lifted paths -/

/-- **A lift through a locally invertible holomorphic map is differentiable**: if `P ∘ w = f` near `y₀`, `w` is continuous at `y₀` and `P' (w y₀) ≠ 0`, then
`w' (y₀) = f' (y₀) / P' (w y₀)`. -/
theorem lift_hasDerivAt {P : ℂ → ℂ} {w f : ℝ → ℂ} {y₀ : ℝ} {v : ℂ} (hP : AnalyticAt ℂ P (w y₀)) (hP' : deriv P (w y₀) ≠ 0) (hw : ContinuousAt w y₀)
    (he : ∀ᶠ y in 𝓝 y₀, P (w y) = f y) (hf : HasDerivAt f v y₀) : HasDerivAt w ((deriv P (w y₀))⁻¹ * v) y₀ := by
  have hs : HasStrictDerivAt P (deriv P (w y₀)) (w y₀) := hP.hasStrictDerivAt
  have h1 := hs.to_localInverse hP'
  have h0 : P (w y₀) = f y₀ := he.self_of_nhds
  rw [h0] at h1
  have h2 := h1.hasDerivAt.comp y₀ hf
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [he, hw.eventually (hs.eventually_left_inverse hP')] with y h3 h4
  simp only [Function.comp_apply, ← h3]; exact h4.symm

/-- **The length of a lifted path** in the metric `ρ`, which dominates `s |Ψ'|` in the metric of `P`, is at least the change of `s Im Ψ`. Here `w` lifts `f` through `P`,
and `P' ∘ w ≠ 0` off a countable set of times. -/
theorem len_lift {r c d s : ℝ} (hcd : c ≤ d) (hs : 0 ≤ s) {P Ψ : ℂ → ℂ} (hP : DifferentiableOn ℂ P (S r)) (hΨ : DifferentiableOn ℂ Ψ (S r))
    {w f v : ℝ → ℂ} (hwc : ContinuousOn w (Icc c d)) (hwS : ∀ y ∈ Icc c d, w y ∈ S r) (he : ∀ y ∈ Icc c d, P (w y) = f y)
    (hf : ∀ y ∈ Ioo c d, HasDerivAt f (v y) y) {E : Set ℝ} (hE : E.Countable) (hE' : ∀ y ∈ Ioo c d \ E, deriv P (w y) ≠ 0)
    {ρ : ℂ → ℝ≥0∞} (hρ : ∀ z ∈ S r, deriv P z ≠ 0 → ENNReal.ofReal (s * ‖deriv Ψ z‖) ≤ ρ z * ENNReal.ofReal ‖deriv P z‖) :
    ENNReal.ofReal (s * |(Ψ (w d)).im - (Ψ (w c)).im|) ≤ ∫⁻ y in Ioo c d, ρ (w y) * ENNReal.ofReal ‖v y‖ := by
  set x : ℝ → ℝ := fun y => s * (Ψ (w y)).im with hx
  set x' : ℝ → ℝ := fun y => s * (deriv Ψ (w y) * ((deriv P (w y))⁻¹ * v y)).im with hx'
  have hd : ∀ y ∈ Ioo c d \ E, HasDerivAt x (x' y) y := fun y hy => by
    have hyI : Icc c d ∈ 𝓝 y := Icc_mem_nhds hy.1.1 hy.1.2
    have hS : S r ∈ 𝓝 (w y) := (isOpen_S r).mem_nhds (hwS y (Ioo_subset_Icc_self hy.1))
    have h1 := lift_hasDerivAt (hP.analyticAt hS) (hE' y hy) (hwc.continuousAt hyI) (Filter.mem_of_superset hyI fun y' hy' => he y' hy') (hf y hy.1)
    have h2 := ((hΨ.differentiableAt hS).hasDerivAt.comp y h1)
    exact (imCLM.hasFDerivAt.comp_hasDerivAt y h2).const_mul s
  have hc : ContinuousOn x (Icc c d) := continuousOn_const.mul (continuous_im.comp_continuousOn (hΨ.continuousOn.comp hwc fun y hy => hwS y hy))
  have hb : ∀ y ∈ Ioo c d \ E, ENNReal.ofReal |x' y| ≤ ρ (w y) * ENNReal.ofReal ‖v y‖ := fun y hy => by
    have hz := hwS y (Ioo_subset_Icc_self hy.1)
    have hP0 := hE' y hy
    have hn : 0 < ‖deriv P (w y)‖ := norm_pos_iff.2 hP0
    have h1 : |x' y| ≤ s * ‖deriv Ψ (w y)‖ * (‖deriv P (w y)‖⁻¹ * ‖v y‖) := by
      rw [hx']; dsimp only
      rw [abs_mul, abs_of_nonneg hs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans ?_) hs
      rw [norm_mul, norm_mul, norm_inv]
    calc ENNReal.ofReal |x' y| ≤ ENNReal.ofReal (s * ‖deriv Ψ (w y)‖) * ENNReal.ofReal (‖deriv P (w y)‖⁻¹ * ‖v y‖) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal h1
      _ ≤ ρ (w y) * ENNReal.ofReal ‖deriv P (w y)‖ * ENNReal.ofReal (‖deriv P (w y)‖⁻¹ * ‖v y‖) := by gcongr; exact hρ _ hz hP0
      _ = ρ (w y) * ENNReal.ofReal ‖v y‖ := by
          rw [mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have e : s * |(Ψ (w d)).im - (Ψ (w c)).im| = |x d - x c| := by rw [hx]; dsimp only; rw [← mul_sub, abs_mul, abs_of_nonneg hs]
  rw [e]
  rcases le_total 0 (x d - x c) with h | h
  · rw [abs_of_nonneg h]; exact sub_le_lintegral hcd hE hc hd hb
  · rw [abs_of_nonpos h, neg_sub]
    have hd' : ∀ y ∈ Ioo c d \ E, HasDerivAt (fun y => -x y) (-x' y) y := fun y hy => (hd y hy).neg
    have := sub_le_lintegral (g := fun y => ρ (w y) * ENNReal.ofReal ‖v y‖) hcd hE hc.neg hd' (fun y hy => by rw [abs_neg]; exact hb y hy)
    simpa [sub_eq_add_neg, add_comm] using this

/-! ## 2. The area of the flat metric -/

/-- `∫ (s |Ψ'|)² ≤ s² a`: `Ψ` maps `S r` injectively into `(0, a) × (0, 1)`. -/
theorem flat_area {r lo hi a s : ℝ} (hs : 0 ≤ s) {Φ Ψ : ℂ → ℂ} (q : QU r lo hi a Φ Ψ) :
    ∫⁻ z in S r, ENNReal.ofReal (s * ‖deriv Ψ z‖) ^ 2 ≤ ENNReal.ofReal (s ^ 2 * a) := by
  have hSm : MeasurableSet (S r) := (isOpen_S r).measurableSet
  have hd : ∀ z ∈ S r, HasFDerivWithinAt Ψ ((ContinuousLinearMap.toSpanSingleton ℂ (deriv Ψ z)).restrictScalars ℝ) (S r) z := fun z hz =>
    ((q.d'.differentiableAt ((isOpen_S r).mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hinj : InjOn Ψ (S r) := fun z hz w hw hzw => by rw [← q.r z hz, ← q.r w hw, hzw]
  have h5 : volume (Ψ '' S r) ≤ ENNReal.ofReal a := by
    calc _ ≤ volume (Bx a) := measure_mono (by rintro _ ⟨z, hz, rfl⟩; exact q.m' hz)
      _ = _ := by rw [Bx,GeneralMultibrot.CanonicalIdeal.strip_vol measurableSet_Ioo,Real.volume_Ioo]; simp
  have h6 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm hd hinj 1
  simp only [Pi.one_apply, mul_one, setLIntegral_one, GeneralMultibrot.Levin.abs_det_complex_mul] at h6
  have e1 : ∀ z, ENNReal.ofReal (s * ‖deriv Ψ z‖) ^ 2 = ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (‖deriv Ψ z‖ ^ 2) := fun z => by
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ENNReal.ofReal_mul (by positivity)]
  simp only [e1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h6, ENNReal.ofReal_mul (by positivity)]
  gcongr


/-- The actual marked whole-class flat metric with finite low
and far cutoff endpoints. Its area is exactly bounded by
`a.wid/(1-δ₁-δ₂)^2`; the same single measurable metric tests every
physical class-mate (in either orientation), regardless of sheet
multiplicity. This is the concrete planar metric for `RawMeasuredSegments.test`. -/
theorem actual_marked_class_test_for_immersion {ι:Type}{Y:Set ℂ}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y F P h)(a:Arc P h)(R:Rec a)(G:ℂ→ℂ)
    (hG:DifferentiableOn ℂ G (S (h a.e)))(hGne:∀z∈S (h a.e),deriv G z≠0)
    {δ₁ δ₂:ℝ}(hδ:δ₁+δ₂<1):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (a.wid/(1-δ₁-δ₂)^2)∧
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
  have hP:DifferentiableOn ℂ G U:=hG
  have hp:Continuous (fun z:U=>G z):=continuousOn_iff_continuous_restrict.1 hP.continuousOn
  have hne:∀z∈U,deriv G z≠0:=hGne
  have hli:=actual_holomorphic_local_inj hU hP hne
  obtain ⟨ρ,hρ,hA,hPoint,-⟩:=actual_explicit_conformal_metric_push (J:=ℝ) hU hP hp hli r hr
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
    have hL:=len_lift (ρ:=fun z=>ρ (G z)) hcd hs.le hP R.q.d' hwc hwS he hf
      (E:=∅) Set.countable_empty (fun u hu=>hne _ (hwS _ (Ioo_subset_Icc_self hu.1)))
      (fun z hz _=>by simpa only [r,scale,ofReal_norm] using hPoint ⟨z,hz⟩)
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
    refine (hOne.trans hL).trans_eq ?_
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro u hu
    change ρ (G (w u))*ENNReal.ofReal ‖v u‖=ρ (f u)*ENNReal.ofReal ‖v u‖
    rw [he u (Ioo_subset_Icc_self hu)]

/-- The canonical representative itself is a special case of the
actual planar immersion theorem, with the same single metric. -/
theorem actual_marked_class_test {ι:Type}{Y:Set ℂ}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y F P h)(a:Arc P h)(R:Rec a){δ₁ δ₂:ℝ}(hδ:δ₁+δ₂<1):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (a.wid/(1-δ₁-δ₂)^2)∧
      ∀(c d:ℝ)(w f v:ℝ→ℂ),c≤d→ContinuousOn w (Icc c d)→(∀u∈Icc c d,w u∈S (h a.e))→
        (∀u∈Icc c d,P a.e (w u)=f u)→(∀u∈Ioo c d,HasDerivAt f (v u) u)→
        ((w c).im/h a.e≤δ₁∧(a.T (w d)).im/h a.f≤δ₂∨
           (a.T (w c)).im/h a.f≤δ₂∧(w d).im/h a.e≤δ₁)→
        1≤∫⁻u in Ioo c d,ρ (f u)*ENNReal.ofReal ‖v u‖:=
  actual_marked_class_test_for_immersion H a R (P a.e) (H.af a.e).diff (H.af a.e).deriv_ne hδ

/-- For the finitely many selected original classes a sufficiently
small true cutoff gives the exact Base allowance `wid+1 = X+3`.
The immersion can be the particular genuine SOURCE inverse sheet,
not the full polynomial pullback of every possible source class. -/
theorem actual_selected_class_test {ι:Type}{Y:Set ℂ}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y F P h)(a:Arc P h)(R:Rec a)(G:ℂ→ℂ)
    (hG:DifferentiableOn ℂ G (S (h a.e)))(hGne:∀z∈S (h a.e),deriv G z≠0)
    {δ₁ δ₂:ℝ}(hδ:δ₁+δ₂<1)(hCost:2*(δ₁+δ₂)*(a.wid+1)≤1):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (a.wid+1)∧
      ∀(c d:ℝ)(w f v:ℝ→ℂ),c≤d→ContinuousOn w (Icc c d)→(∀u∈Icc c d,w u∈S (h a.e))→
        (∀u∈Icc c d,G (w u)=f u)→(∀u∈Ioo c d,HasDerivAt f (v u) u)→
        ((w c).im/h a.e≤δ₁∧(a.T (w d)).im/h a.f≤δ₂∨
           (a.T (w c)).im/h a.f≤δ₂∧(w d).im/h a.e≤δ₁)→
        1≤∫⁻u in Ioo c d,ρ (f u)*ENNReal.ofReal ‖v u‖:=by
  obtain ⟨ρ,hρ,hArea,hL⟩:=actual_marked_class_test_for_immersion H a R G hG hGne hδ
  refine ⟨ρ,hρ,hArea.trans (ENNReal.ofReal_le_ofReal ?_),hL⟩
  have hW:0≤a.wid:=by rw [R.wid];exact R.q.pos.le
  have h1:0<1-δ₁-δ₂:=by linarith
  rw [div_le_iff₀ (by positivity)]
  have hPos:0≤(δ₁+δ₂)^2*(a.wid+1):=by positivity
  nlinarith

/-- The exact source coefficient `1.1` follows from the genuine
sum of two normalized collar heights at most `1/25`, independently
of period and degree. -/
theorem actual_marked_class_test_11 {ι:Type}{Y:Set ℂ}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y F P h)(a:Arc P h)(R:Rec a){δ₁ δ₂:ℝ}(hδ:δ₁+δ₂≤1/25):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (1.1*(max a.wid 2))∧
      ∀(c d:ℝ)(w f v:ℝ→ℂ),c≤d→ContinuousOn w (Icc c d)→(∀u∈Icc c d,w u∈S (h a.e))→
        (∀u∈Icc c d,P a.e (w u)=f u)→(∀u∈Ioo c d,HasDerivAt f (v u) u)→
        ((w c).im/h a.e≤δ₁∧(a.T (w d)).im/h a.f≤δ₂∨
           (a.T (w c)).im/h a.f≤δ₂∧(w d).im/h a.e≤δ₁)→
        1≤∫⁻u in Ioo c d,ρ (f u)*ENNReal.ofReal ‖v u‖:=by
  obtain ⟨ρ,hρ,hArea,hL⟩:=actual_marked_class_test H a R (show δ₁+δ₂<1 by linarith)
  refine ⟨ρ,hρ,hArea.trans (ENNReal.ofReal_le_ofReal ?_),hL⟩
  have h1:0<1-δ₁-δ₂:=by linarith
  have hW:0≤a.wid:=by rw [R.wid];exact R.q.pos.le
  have h2:(24/25:ℝ)^2≤(1-δ₁-δ₂)^2:=by gcongr;linarith
  rw [div_le_iff₀ (by positivity)]
  have hm:=le_max_left a.wid 2
  have hMax:0≤max a.wid 2:=by linarith [le_max_right a.wid 2]
  have hCoef:1≤1.1*(1-δ₁-δ₂)^2:=by nlinarith
  have hP:=mul_le_mul_of_nonneg_left hCoef hMax
  nlinarith [hP]

end GeneralMultibrot.ActualPrimitiveAlignedClassMetric

end
