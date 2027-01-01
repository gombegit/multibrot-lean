/-
Actual measured AL retained family into the physical prefix
registry. The width lower is derived from the retained transverse
Lebesgue mass, with the true immersed physical lift. The side
bounds and H4/obstacle geometry must already be proved.
-/
module
public import GeneralMultibrot.ActualDLSeriesRegistry
public import GeneralMultibrot.ActualDLMeasuredRecord

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLVerticalMeasure
open GeneralMultibrot.ActualDLSeriesMetric
open GeneralMultibrot.ActualDLMeasuredRecord
open GeneralMultibrot.ActualDLVerifiedRecordGain
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1200000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_measured_registry_record_data {R M δ V:ℝ}{N Dmax m:ℕ}
    {q₀:ℂ→ℂ}(qd:DifferentiableOn ℂ q₀ (Bx R))(qi:InjOn q₀ (Bx R))
    (T:Set ℝ)(hT:T⊆Ioo 0 R)(hMeas:MeasurableSet T)
    (hMass:ENNReal.ofReal ((1-2*δ)*R)≤volume T)
    {X:Set ℂ}(hX:IsOpen X){J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J X)(Jn:∀z∈X,deriv J z≠0)
    {U:Set ℂ}{Q q:ℂ→ℂ}(H:PhysicalRect R U Q q)
    (G C:Set (Curve Ipar ℂ))(A:Fin N→Set (Curve Ipar ℂ))
    (hLift:∀γ∈leafFamily qd T hT,
      ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar X),
        smoothCurve g gd.continuousOn∈G∧
          Subcurve γ (smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm)))
    (hPaths:∀γ∈G,SeriesMetricPath (physicalPrefixRegistry C A) U Q R γ)
    (hA:∀i,width volume (A i)≤ENNReal.ofReal (GeneralMultibrot.ActualDLPhysicalSide.sideConstant Dmax m*(M+1)))
    (hC:width volume C≤ENNReal.ofReal (V*(M+1))):
    Nonempty (VerifiedRecordData R M δ N Dmax m V):=
  actual_registry_record_data H G C A (hMass.trans
    (actual_measured_family_lift_lower qd qi T hT hMeas hX Jd Jn G hLift))
    hPaths hA hC

end GeneralMultibrot.ActualDLRealAttachment
