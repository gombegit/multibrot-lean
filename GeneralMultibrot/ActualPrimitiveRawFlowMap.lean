/- Transfer the physical plane test metric to the very same measured
flow in its actual source coordinate space. The source map is a
measurable physical coordinate, the target measure its pushforward,
not an independent chosen area measure. -/
module
public import GeneralMultibrot.ActualPrimitiveRetainedMetricFamily
@[expose] public section
noncomputable section
open Set Function MeasureTheory ENNReal
open GeneralMultibrot.FoliatedRectangleFlow (Flow)
namespace GeneralMultibrot.ActualPrimitiveRawFlowMap
variable {Λ Y:Type*}[MeasurableSpace Λ][MeasurableSpace Y]{μ:Measure Λ}{AN:Measure Y}{κ:ℝ≥0∞}
variable (F:Flow μ AN κ)(q:Y→ℂ)(hq:Measurable q)
def physicalFlow:Flow μ (Measure.map q AN) κ where
  pos:=q∘F.pos
  speed:=F.speed
  pos_meas:=hq.comp F.pos_meas
  speed_meas:=F.speed_meas
  area_le S hS:=by
    have h:=F.area_le (q⁻¹'S) (hq hS)
    rw [Measure.map_apply hq hS]
    exact h

theorem actual_physical_flow_length (ρ:ℂ→ℝ≥0∞)(l:Λ)(T:Set ℝ):
    F.len (ρ∘q) l T=(physicalFlow F q hq).len ρ l T:=rfl

include hq in
theorem actual_physical_metric_area (ρ:ℂ→ℝ≥0∞)(hρ:Measurable ρ):
    (∫⁻z,(ρ∘q) z ^ 2 ∂AN)=∫⁻x,ρ x ^ 2 ∂(Measure.map q AN):=by
  rw [lintegral_map (hρ.pow_const 2) hq]
  rfl
end GeneralMultibrot.ActualPrimitiveRawFlowMap
#print axioms GeneralMultibrot.ActualPrimitiveRawFlowMap.actual_physical_metric_area
#print axioms GeneralMultibrot.ActualPrimitiveRawFlowMap.physicalFlow
