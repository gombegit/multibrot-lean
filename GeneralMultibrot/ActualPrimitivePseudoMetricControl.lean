/- Literal real target-lift metric test data, independent of construction of the metrics. -/
module
public import GeneralMultibrot.CanonicalIdealA
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory Metric
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
namespace GeneralMultibrot.ActualPrimitivePseudoUniformMetricTests
set_option autoImplicit false
def QRTargetLiftMetricControl (P R:ℂ→ℂ)(k ε:ℝ)(C:Set ℝ)(ρ:ℂ→ℝ≥0∞):Prop:=
    ∀{s t:ℝ}{ζ ζ' γ v:ℝ→ℂ},s<t→
      (∀u∈Icc s t,HasDerivAt ζ (ζ' u) u)→ContinuousOn ζ' (Icc s t)→
      (∀u∈Icc s t,ζ u∈S k)→(ζ s).im≤ε*k→(1-ε)*k≤(ζ t).im→infDist (-(ζ t).re/k) C≤ε→
      (∀u∈Icc s t,γ u=P (R (ζ u)))→(∀u∈Icc s t,HasDerivAt γ (v u) u)→
      1≤∫⁻u in Ioc s t,ρ (γ u)*‖v u‖ₑ


end GeneralMultibrot.ActualPrimitivePseudoUniformMetricTests
