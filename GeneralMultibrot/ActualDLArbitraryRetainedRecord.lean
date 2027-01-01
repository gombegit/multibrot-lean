/- Actual arbitrary retained transverse set to physical
DL-series record. Same smooth lift and its literal projected
subcurve, no replacement by a measurable family and no charging
global degree to the nested inclusion. The geometric
prefix/registry and core coordinate inputs must still be
constructed from actual lagged H4 data. Source-only recovery. -/
module
public import GeneralMultibrot.ActualDLSeriesRegistry
public import GeneralMultibrot.ActualDLOuterVerticalWidth
public import GeneralMultibrot.ActualDLCoreLiftWidth
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLVerticalMeasure GeneralMultibrot.ActualDLOuterVerticalWidth
open GeneralMultibrot.ActualDLCoreLiftWidth
open GeneralMultibrot.ActualDLWaveArcAssembly (actual_subcurve_family_mono)
open GeneralMultibrot.ActualDLSeriesMetric GeneralMultibrot.ActualDLVerifiedRecordGain
open GeneralMultibrot.ActualDLPhysicalSide
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_outer_family_lift_lower {R:ℝ}{q:ℂ→ℂ}
    (qd:DifferentiableOn ℂ q (Bx R))(qi:InjOn q (Bx R))
    (T:Set ℝ)(hT:T⊆Ioo 0 R)
    {U:Set ℂ}(hU:IsOpen U){J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J U)(Jn:∀z∈U,deriv J z≠0)
    (G:Set (Curve Ipar ℂ))
    (hLift:∀γ∈leafFamily qd T hT,
      ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
        smoothCurve g gd.continuousOn∈G∧
          Subcurve γ (smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm))):
    volume T≤width volume G:=by
  let Δ:Set (Curve Ipar ℂ):={β|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
    smoothCurve g gd.continuousOn∈G∧β=smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm)}
  have hw:=actual_smooth_leaf_outer_width qd qi T hT
  refine hw.symm.le.trans ((actual_subcurve_family_mono (Δ:=Δ) ?_).trans
    (actual_smooth_lift_width_lower hU Jd Jn Δ G fun _ h=>h))
  intro γ hγ
  obtain ⟨g,gd,gm,hg,hsub⟩:=hLift γ hγ
  exact ⟨_,⟨g,gd,gm,hg,rfl⟩,hsub⟩

/-- Physical record constructor from outer transverse mass.
Exactly the same lifted g is used for the series-prefix
registry, later core traversal, and W3 physical width transfer.
No global injectivity or actual topological degree of J is
assumed; J is the genuine holomorphic immersion. -/
theorem actual_outer_registry_record_data {R M δ V:ℝ}{N Dmax m:ℕ}
    {q₀:ℂ→ℂ}(qd:DifferentiableOn ℂ q₀ (Bx R))(qi:InjOn q₀ (Bx R))
    (T:Set ℝ)(hT:T⊆Ioo 0 R)
    (hMass:ENNReal.ofReal ((1-δ)*R)≤volume T)(hδ:0≤δ)(hR:0≤R)
    {X:Set ℂ}(hX:IsOpen X){J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J X)(Jn:∀z∈X,deriv J z≠0)
    {U:Set ℂ}{Q q:ℂ→ℂ}(H:PhysicalRect R U Q q)
    (G C:Set (Curve Ipar ℂ))(A:Fin N→Set (Curve Ipar ℂ))
    (hLift:∀γ∈leafFamily qd T hT,
      ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar X),
        smoothCurve g gd.continuousOn∈G∧
          Subcurve γ (smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm)))
    (hPaths:∀γ∈G,SeriesMetricPath (physicalPrefixRegistry C A) U Q R γ)
    (hA:∀i,width volume (A i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))
    (hC:width volume C≤ENNReal.ofReal (V*(M+1))):
    Nonempty (VerifiedRecordData R M δ N Dmax m V):=
  actual_registry_record_data H G C A
    ((ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hδ hR] : (1-2*δ)*R≤(1-δ)*R)).trans
      (hMass.trans (actual_outer_family_lift_lower qd qi T hT hX Jd Jn G hLift)))
    hPaths hA hC

end GeneralMultibrot.ActualDLRealAttachment
