/- Exact conformal width of an arbitrary measurable subfamily of
genuinely vertical leaves of an actual embedded rectangle. No
interval/convexity assumption on the selected transverse set.
Fubini and Cauchy-Schwarz give the lower bound; the supported flat
metric gives the upper bound; actual holomorphic projection at
multiplicity one transfers equality to the physical rectangle. -/
module
public import GeneralMultibrot.ActualAnnularCrossWidth

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex Metric
open scoped ENNReal Real
open GeneralMultibrot.ParametricWidth GeneralMultibrot.PhysicalHolomorphicWidth
open GeneralMultibrot.HolomorphicImmersionArea
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalQuadCore (bx_pt)
open GeneralMultibrot.RectangularTrimming (actual_holomorphic_local_inj)
namespace GeneralMultibrot.ActualMeasuredVerticalWidth
set_option maxHeartbeats 7000000
abbrev Ipar:=Ioo (0:ℝ) 1

/-- Normalized vertical unit-speed curve, in the actual open strip. -/
def verticalCurve {a:ℝ} (x:ℝ) (hx:x∈Ioo 0 a):Curve Ipar (Bx a):=
  ⟨⟨fun t=>⟨(x:ℂ)+(t:ℂ)*I,bx_pt hx t.2⟩,(by fun_prop)⟩,volume.comap Subtype.val⟩

def verticalFamily {a:ℝ} (S:Set ℝ) (hS:S⊆Ioo 0 a):Set (Curve Ipar (Bx a)):=
  {γ|∃(x:ℝ)(hx:x∈S),γ=verticalCurve x (hS hx)}

/-- Width in the normalized physical flat rectangle equals the
actual Lebesgue mass of ANY measurable selected transverse set. -/
theorem measured_vertical_width {a:ℝ} (S:Set ℝ) (hS:S⊆Ioo 0 a) (hSm:MeasurableSet S):
    width (physicalArea (Bx a)) (verticalFamily S hS)=volume S:=by
  classical
  let U:=Bx a
  have hU:IsOpen U:=isOpen_Bx a
  let σ:ℂ→ℝ≥0∞:=fun z=>S.indicator (fun _=>1) z.re
  have hσ:Measurable σ:=(measurable_one.indicator hSm).comp continuous_re.measurable
  let ρ:U→ℝ≥0∞:=fun z=>σ z
  have hρ:Measurable ρ:=hσ.comp measurable_subtype_coe
  have hAd:admissible (verticalFamily S hS) ρ:=by
    refine ⟨hρ,?_⟩
    rintro γ ⟨x,hx,rfl⟩
    change 1≤∫⁻ t:Ipar,σ ((x:ℂ)+(t:ℂ)*I) ∂volume.comap Subtype.val
    have he:(fun t:Ipar=>σ ((x:ℂ)+(t:ℂ)*I))=fun _=>1:=by funext t;simp [σ,hx]
    rw [he,lintegral_subtype_comap measurableSet_Ioo (fun _:ℝ=>(1:ℝ≥0∞)),lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo]
    norm_num
  have hEnergy:∫⁻ z:U,(ρ z)^2 ∂physicalArea U=volume S:=by
    change ∫⁻ z:U,(σ z)^2 ∂volume.comap Subtype.val=volume S
    rw [lintegral_subtype_comap hU.measurableSet (fun z=>(σ z)^2),←box_int (hσ.pow_const 2)]
    have hLine(x:ℝ):∫⁻ t in Ipar,(σ ((x:ℂ)+(t:ℂ)*I))^2=S.indicator (fun _=>1) x:=by
      have he:(fun t:ℝ=>(σ ((x:ℂ)+(t:ℂ)*I))^2)=fun _=>S.indicator (fun _=>1) x:=by
        funext t;by_cases hx:x∈S <;> simp [σ,hx]
      rw [he,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo]
      norm_num
    simp_rw [hLine]
    rw [lintegral_indicator hSm,Measure.restrict_restrict hSm,inter_eq_left.mpr hS,lintegral_const,Measure.restrict_apply_univ,one_mul]
  apply le_antisymm ((width_le_area hAd).trans_eq hEnergy)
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
    have H:(∫⁻ x in S,(1:ℝ≥0∞))≤∫⁻ x in S,∫⁻ t in Ipar,σ' ((x:ℂ)+(t:ℂ)*I)^2:=setLIntegral_mono' hSm (fun x hx=>hLine2 x hx)
    rw [lintegral_const,Measure.restrict_apply_univ,one_mul] at H
    exact H.trans (lintegral_mono' (Measure.restrict_mono hS le_rfl) le_rfl)
  change volume S≤∫⁻ z:U,(ρ'.1 z)^2 ∂volume.comap Subtype.val
  have he:(fun z:U=>(ρ'.1 z)^2)=(fun z:U=>(σ' z)^2):=funext fun z=>by rw [hExt]
  rw [he,lintegral_subtype_comap hU.measurableSet (fun z=>(σ' z)^2)]
  exact hMass

/-- Exact transfer to the true physical holomorphic image, by
multiplicity one. Both inequalities are actual physical width laws. -/
theorem actual_embedded_measured_vertical_width {a:ℝ} {Q:ℂ→ℂ}
    (Qd:DifferentiableOn ℂ Q (Bx a)) (Qi:InjOn Q (Bx a))
    (S:Set ℝ) (hS:S⊆Ioo 0 a) (hSm:MeasurableSet S):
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
  have hW:width (physicalArea U) Γ'=volume S:=measured_vertical_width S hS hSm
  have hUpper:width volume Γ≤width (physicalArea U) Γ':=by
    apply actual_holomorphic_overflow_width hU Qd hp hl Γ Γ'
    rintro γ ⟨β,⟨f,hf,rfl⟩,rfl⟩
    exact ⟨f,hf,⟨ContinuousMap.id _,by simp⟩⟩
  have hLow:width (physicalArea U) Γ'≤width volume Γ:=by
    have hcard(b:ℂ):((fun z:U=>Q z) ⁻¹' {b}).encard≤1:=Set.encard_le_one_iff.2 (fun z w hz hw=>hInj' (hz.trans hw.symm))
    have h:=actual_holomorphic_projection_width hU Qd hp hl 1 one_pos hcard Γ'
    simpa [Γ] using h
  exact (le_antisymm hUpper hLow).trans hW

end GeneralMultibrot.ActualMeasuredVerticalWidth
