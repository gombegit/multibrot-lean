/- Exact outer conformal width of an arbitrary measurable subfamily of
genuinely vertical leaves of an actual embedded rectangle. No
interval/convexity assumption on the selected transverse set.
Fubini and Cauchy-Schwarz give the lower bound; the supported flat
metric gives the upper bound; actual holomorphic projection at
multiplicity one transfers equality to the physical rectangle. -/
module
public import GeneralMultibrot.ActualMeasuredVerticalWidth
public import GeneralMultibrot.ActualWidthSubadditivity
public import GeneralMultibrot.ActualDLVerticalMeasure

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex Metric
open scoped ENNReal Real
open GeneralMultibrot.ParametricWidth GeneralMultibrot.PhysicalHolomorphicWidth
open GeneralMultibrot.HolomorphicImmersionArea
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalQuadCore (bx_pt)
open GeneralMultibrot.RectangularTrimming (actual_holomorphic_local_inj smoothCurveIn smooth_projection_scale)
open GeneralMultibrot.ActualMeasuredVerticalWidth
open GeneralMultibrot.ActualDLVerticalMeasure
namespace GeneralMultibrot.ActualDLOuterVerticalWidth
set_option maxHeartbeats 7000000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Width equals Lebesgue outer measure for an arbitrary transverse
set, not necessarily measurable. Measurable test densities provide
their own measurable section-energy hull of the selected labels. -/
theorem outer_vertical_width {a:ℝ}(S:Set ℝ)(hS:S⊆Ioo 0 a):
    width (physicalArea (Bx a)) (verticalFamily S hS)=volume S:=by
  classical
  let U:=Bx a
  have hU:IsOpen U:=isOpen_Bx a
  apply le_antisymm
  · let E:=toMeasurable volume S∩Ioo 0 a
    have hEm:MeasurableSet E:=(measurableSet_toMeasurable _ _).inter measurableSet_Ioo
    have hE:S⊆E:=fun x hx=>⟨subset_toMeasurable _ _ hx,hS hx⟩
    have hsub:verticalFamily S hS⊆verticalFamily E inter_subset_right:=by
      rintro γ ⟨x,hx,rfl⟩
      exact ⟨x,hE hx,rfl⟩
    exact (actual_width_mono hsub).trans ((measured_vertical_width E inter_subset_right hEm).le.trans
      ((measure_mono (show E⊆toMeasurable volume S from inter_subset_left)).trans_eq (measure_toMeasurable S)))
  unfold width
  refine le_iInf fun ρ'=>?_
  let σ':ℂ→ℝ≥0∞:=Function.extend (Subtype.val:U→ℂ) ρ'.1 (fun _=>0)
  have hσ':Measurable σ':=(MeasurableEmbedding.subtype_coe hU.measurableSet).measurable_extend ρ'.2.1 measurable_const
  have hExt(z:U):σ' z=ρ'.1 z:=Subtype.val_injective.extend_apply _ _ _
  have hLine(x:ℝ)(hx:x∈S):1≤∫⁻ t in Ipar,σ' ((x:ℂ)+(t:ℂ)*I):=by
    have hL:=ρ'.2.2 (verticalCurve x (hS hx)) (show verticalCurve x (hS hx)∈verticalFamily S hS from ⟨x,hx,rfl⟩)
    change 1≤∫⁻ t:Ipar,ρ'.1 ⟨(x:ℂ)+(t:ℂ)*I,bx_pt (hS hx) t.2⟩ ∂volume.comap Subtype.val at hL
    have he:(fun t:Ipar=>ρ'.1 ⟨(x:ℂ)+(t:ℂ)*I,bx_pt (hS hx) t.2⟩)=(fun t:Ipar=>σ' ((x:ℂ)+(t:ℂ)*I)):=
      funext fun t=>(hExt ⟨_,bx_pt (hS hx) t.2⟩).symm
    rw [he,lintegral_subtype_comap measurableSet_Ioo (fun t:ℝ=>σ' ((x:ℂ)+(t:ℂ)*I))] at hL
    exact hL
  have hLine2(x:ℝ)(hx:x∈S):1≤∫⁻ t in Ipar,(σ' ((x:ℂ)+(t:ℂ)*I))^2:=by
    have H:=sq_lintegral_unit_le (f:=fun t=>σ' ((x:ℂ)+(t:ℂ)*I)) (hσ'.comp (by fun_prop))
    exact (show 1≤(∫⁻ t in Ipar,σ' ((x:ℂ)+(t:ℂ)*I))^2 from by simpa only [one_pow] using pow_le_pow_left' (hLine x hx) 2).trans H
  have hMass:volume S≤∫⁻ z in U,(σ' z)^2:=by
    rw [show U=Bx a from rfl,←box_int (hσ'.pow_const 2)]
    let E:Set ℝ:={x|1≤∫⁻ t in Ipar,σ' ((x:ℂ)+(t:ℂ)*I)^2}∩Ioo 0 a
    have hMeas:Measurable (fun x:ℝ=>∫⁻ t in Ipar,σ' ((x:ℂ)+(t:ℂ)*I)^2):=
      ((hσ'.pow_const 2).comp (show Measurable (fun z:ℝ × ℝ=>(z.1:ℂ)+z.2*Complex.I) from by fun_prop)).lintegral_prod_right'
    have hEm:MeasurableSet E:=(measurableSet_le measurable_const hMeas).inter measurableSet_Ioo
    have hSE:S⊆E:=fun x hx=>⟨hLine2 _ hx,hS hx⟩
    have H:(∫⁻ x in E,(1:ℝ≥0∞))≤∫⁻ x in E,∫⁻ t in Ipar,σ' ((x:ℂ)+(t:ℂ)*I)^2:=
      setLIntegral_mono' hEm (fun x hx=>hx.1)
    rw [lintegral_const,Measure.restrict_apply_univ,one_mul] at H
    exact (measure_mono hSE).trans (H.trans (lintegral_mono' (Measure.restrict_mono inter_subset_right le_rfl) le_rfl))
  change volume S≤∫⁻ z:U,(ρ'.1 z)^2 ∂volume.comap Subtype.val
  have he:(fun z:U=>(ρ'.1 z)^2)=(fun z:U=>(σ' z)^2):=funext fun z=>by rw [hExt]
  rw [he,lintegral_subtype_comap hU.measurableSet (fun z=>(σ' z)^2)]
  exact hMass


theorem actual_embedded_outer_vertical_width {a:ℝ} {Q:ℂ→ℂ}
    (Qd:DifferentiableOn ℂ Q (Bx a)) (Qi:InjOn Q (Bx a))
    (S:Set ℝ) (hS:S⊆Ioo 0 a):
    let U:=Bx a
    let hp:Continuous (fun z:U=>Q z):=continuousOn_iff_continuous_restrict.1 Qd.continuousOn
    width volume (project hp '' (scaleCurve (fun z:U=>scale Q z) '' verticalFamily S hS))=volume S:=by
  let U:=Bx a
  have hU:IsOpen U:=isOpen_Bx a
  haveI:PolishSpace U:=hU.polishSpace
  let hp:Continuous (fun z:U=>Q z):=continuousOn_iff_continuous_restrict.1 Qd.continuousOn
  have hInj':Injective (fun z:U=>Q z):=fun z w he=>Subtype.ext (Qi z.2 w.2 he)
  have hl:GeneralMultibrot.LocalPathWidthTransfer.locallyInjective (fun z:U=>Q z):=fun _=>⟨univ,univ_mem,hInj'.injOn⟩
  let Γ':Set (Curve Ipar U):=verticalFamily S hS
  let Γ:Set (Curve Ipar ℂ):=project hp '' (scaleCurve (fun z:U=>scale Q z) '' Γ')
  have hW:width (physicalArea U) Γ'=volume S:=outer_vertical_width S hS
  have hUpper:width volume Γ≤width (physicalArea U) Γ':=by
    apply actual_holomorphic_overflow_width hU Qd hp hl Γ Γ'
    rintro γ ⟨β,⟨f,hf,rfl⟩,rfl⟩
    exact ⟨f,hf,⟨ContinuousMap.id _,by simp⟩⟩
  have hLow:width (physicalArea U) Γ'≤width volume Γ:=by
    have hcard(b:ℂ):((fun z:U=>Q z) ⁻¹' {b}).encard≤1:=Set.encard_le_one_iff.2 (fun z w hz hw=>hInj' (hz.trans hw.symm))
    have h:=actual_holomorphic_projection_width hU Qd hp hl 1 one_pos hcard Γ'
    simpa [Γ] using h
  exact (le_antisymm hUpper hLow).trans hW


theorem actual_smooth_leaf_outer_width {K:ℝ}{q:ℂ→ℂ}
    (qd:DifferentiableOn ℂ q (Bx K))(qi:InjOn q (Bx K))
    (A:Set ℝ)(hA:A⊆Ioo 0 K):
    width volume (leafFamily qd A hA)=volume A:=by
  let U:=Bx K
  have hU:IsOpen U:=isOpen_Bx K
  let hp:Continuous (fun z:U=>q z):=continuousOn_iff_continuous_domRestrict.mp qd.continuousOn
  let Γ:=ActualMeasuredVerticalWidth.verticalFamily A hA
  have he:project hp '' (scaleCurve (fun z:U=>scale q z) '' Γ)=leafFamily qd A hA:=by
    ext γ
    have hV(x:ℝ)(hx:x∈Ioo 0 K):smoothCurveIn (line x) (line_d x).continuous.continuousOn (line_maps hx)=
        ActualMeasuredVerticalWidth.verticalCurve x hx:=by
      unfold smoothCurveIn ActualMeasuredVerticalWidth.verticalCurve
      congr 1
      change (volume.comap (Subtype.val:Ipar→ℝ)).withDensity (fun t=>‖deriv (line x) t‖ₑ)=_
      simp_rw [line_deriv]
      have hI:‖Complex.I‖ₑ=1:=by rw [←ofReal_norm,norm_I,ENNReal.ofReal_one]
      simp [hI]
    constructor
    · rintro ⟨β,⟨α,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
      refine ⟨x,hx,hA hx,?_⟩
      rw [←hV x (hA hx),smooth_projection_scale hU qd hp (line_d x).differentiableOn (line_maps (hA hx))]
    · rintro ⟨x,hx,hx',rfl⟩
      refine ⟨_,⟨ActualMeasuredVerticalWidth.verticalCurve x (hA hx),⟨x,hx,rfl⟩,rfl⟩,?_⟩
      rw [←hV x (hA hx),smooth_projection_scale hU qd hp (line_d x).differentiableOn (line_maps (hA hx))]
  rw [←he]
  exact actual_embedded_outer_vertical_width qd qi A hA


end GeneralMultibrot.ActualDLOuterVerticalWidth
