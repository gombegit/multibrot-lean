/- Genuine KL small-overlap principle for arbitrary measurable
vertical selections in an actual embedded chart, and genuine smooth
competing physical path family. The inequality is an explicit
supported-metric obstruction, with no assumed crossing statistics. -/
module
public import GeneralMultibrot.ActualTransverseChartMetric

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ActualMeasuredVerticalWidth GeneralMultibrot.ActualTransverseChartMetric
namespace GeneralMultibrot.ActualTransverseSmallOverlap
set_option maxHeartbeats 7000000

/-- Every genuinely smooth competing family of sufficiently large
width contains an actual path hitting strictly less than t of the
selected flat transverse mass. t may be any finite positive amount. -/
theorem actual_small_transverse_overlap {a:ℝ} {Q:ℂ→ℂ}
    (Qd:DifferentiableOn ℂ Q (Bx a)) (Qi:InjOn Q (Bx a))
    (E:Set ℝ) (hE:E⊆Ioo 0 a) (hEm:MeasurableSet E)
    (Γ:Set (Curve Ipar ℂ)) (hSmooth:∀γ∈Γ,∃g:ℝ→ℂ,∃gd:DifferentiableOn ℝ g Ipar,γ=smoothCurve g gd.continuousOn)
    {t:ℝ≥0∞} (ht0:t≠0) (htFin:t≠∞)
    (hArea:volume E<width volume Γ*t^2):
    ∃g:ℝ→ℂ,∃gd:DifferentiableOn ℝ g Ipar,
      smoothCurve g gd.continuousOn∈Γ∧volume (transverseHits (a:=a) Q E g)<t:=by
  classical
  obtain ⟨ρ,hρ,hρArea,hLength⟩:=actual_transverse_chart_metric Qd Qi E hE hEm
  by_contra! hNo
  let σ:ℂ→ℝ≥0∞:=fun z=>t⁻¹*ρ z
  have hσ:Measurable σ:=hρ.const_mul _
  have hAd:admissible Γ σ:=by
    refine ⟨hσ,?_⟩
    intro γ hγ
    obtain ⟨g,gd,rfl⟩:=hSmooth γ hγ
    have hLen:t≤length (smoothCurve g gd.continuousOn) ρ:=(hNo g gd hγ).trans (hLength g gd)
    have hScale:length (smoothCurve g gd.continuousOn) σ=t⁻¹*length (smoothCurve g gd.continuousOn) ρ:=by
      unfold length
      exact lintegral_const_mul _ (hρ.comp (smoothCurve g gd.continuousOn).path.continuous.measurable)
    rw [hScale]
    calc
      1=t⁻¹*t:=(ENNReal.inv_mul_cancel ht0 htFin).symm
      _≤t⁻¹*length (smoothCurve g gd.continuousOn) ρ:=by gcongr
  have hW:=width_le_area (ν:=volume) hAd
  have hAreaMetric:(∫⁻z:ℂ,(σ z)^2)=(t⁻¹)^2*volume E:=by
    change (∫⁻z:ℂ,(t⁻¹*ρ z)^2)=(t⁻¹)^2*volume E
    simp only [mul_pow]
    rw [lintegral_const_mul _ (hρ.pow_const 2),hρArea]
  rw [hAreaMetric] at hW
  have hBound:width volume Γ*t^2≤volume E:=by
    calc
      _≤((t⁻¹)^2*volume E)*t^2:=by gcongr
      _=((t⁻¹*t)^2)*volume E:=by ring
      _=volume E:=by rw [ENNReal.inv_mul_cancel ht0 htFin,one_pow,one_mul]
  exact (not_lt_of_ge hBound hArea)

end GeneralMultibrot.ActualTransverseSmallOverlap
