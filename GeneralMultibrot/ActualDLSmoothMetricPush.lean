/-
Private general-degree Multibrot. Arbitrary Borel coordinate test
metric pushes through the genuine analytic immersion of smooth
physical lifted paths (W3). The measure remains the true physical
Lebesgue area, with no sheet bound.
-/
module
public import GeneralMultibrot.SmoothPhysicalOverflow

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.PhysicalHolomorphicWidth (actual_holomorphic_overflow_width scale)
open GeneralMultibrot.HolomorphicImmersionArea (physicalArea)
noncomputable section
namespace GeneralMultibrot.ActualDLSmoothMetricPush
set_option maxHeartbeats 1400000
abbrev Ipar:=Ioo (0:ℝ) 1

/-- W3 for a prescribed actual Borel metric on the true source
coordinate surface, rather than just a flat window. -/
theorem actual_smooth_metric_overflow {U:Set ℂ}(hU:IsOpen U)
    {P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P U)(Pn:∀z∈U,deriv P z≠0)
    {ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
      γ=smoothCurve (P∘g) (Pd.continuousOn.comp gd.continuousOn gm)∧
      1≤length (smoothCurve g gd.continuousOn) ρ):
    width volume Γ≤∫⁻z,ρ z^2:=by
  letI:PolishSpace U:=hU.polishSpace
  let p:U→ℂ:=fun z=>P z
  have hp:Continuous p:=continuousOn_iff_continuous_domRestrict.mp Pd.continuousOn
  have hl:=actual_holomorphic_local_inj hU Pd Pn
  let Γ':Set (Curve Ipar U):={β|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
    β=smoothCurveIn g gd.continuousOn gm∧1≤length (smoothCurve g gd.continuousOn) ρ}
  refine (actual_holomorphic_overflow_width hU Pd hp hl Γ Γ' ?_).trans ?_
  · intro γ hγ
    obtain ⟨g,gd,gm,rfl,hlen⟩:=hΓ γ hγ
    refine ⟨smoothCurveIn g gd.continuousOn gm,⟨g,gd,gm,rfl,hlen⟩,?_⟩
    rw [smooth_projection_scale hU Pd hp gd gm]
    exact ⟨ContinuousMap.id _,by simp⟩
  let σ:U→ℝ≥0∞:=fun z=>ρ z
  have ha:admissible Γ' σ:=by
    refine ⟨hρ.comp measurable_subtype_coe,?_⟩
    rintro β ⟨g,gd,gm,rfl,hlen⟩
    exact hlen
  refine (width_le_area (ν:=physicalArea U) ha).trans ?_
  change (∫⁻ z:U,(ρ z)^2 ∂volume.comap Subtype.val)≤_
  rw [lintegral_subtype_comap hU.measurableSet (fun z=>(ρ z)^2)]
  exact setLIntegral_le_lintegral _ _

end GeneralMultibrot.ActualDLSmoothMetricPush
