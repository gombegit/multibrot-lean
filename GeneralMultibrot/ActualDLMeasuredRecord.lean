/-
Private general-degree Multibrot. Bridge from the true selected
measurable AL leaf parameters and their literal smooth physical
lifts to the DL overlapping-series gain input.
-/
module
public import GeneralMultibrot.ActualDLRecordGain

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualDLVerticalMeasure
open GeneralMultibrot.ActualDLCoreLiftWidth
open GeneralMultibrot.ActualDLWaveArcAssembly (actual_subcurve_family_mono)
open GeneralMultibrot.ActualDLPhysicalSide
open GeneralMultibrot.ActualDLSeriesMetric
open GeneralMultibrot.ActualDLRecordGain
noncomputable section
namespace GeneralMultibrot.ActualDLMeasuredRecord
set_option maxHeartbeats 1800000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Genuine measurable leaf set gives exactly its transverse
measure as the physical width. The complete or partial lifts
under the actual immersion cannot lose that width. -/
theorem actual_measured_family_lift_lower {R:ℝ}{q:ℂ→ℂ}
    (qd:DifferentiableOn ℂ q (Bx R))(qi:InjOn q (Bx R))
    (T:Set ℝ)(hT:T⊆Ioo 0 R)(hMeas:MeasurableSet T)
    {U:Set ℂ}(hU:IsOpen U){J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J U)(Jn:∀z∈U,deriv J z≠0)
    (G:Set (Curve Ipar ℂ))
    (hLift:∀γ∈leafFamily qd T hT,
      ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
        smoothCurve g gd.continuousOn∈G∧
          Subcurve γ (smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm))):
    volume T≤width volume G:=by
  let Δ:Set (Curve Ipar ℂ):={β|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
    smoothCurve g gd.continuousOn∈G∧β=smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm)}
  have hw:=actual_smooth_leaf_width qd qi T hT hMeas
  refine hw.symm.le.trans ((actual_subcurve_family_mono (Δ:=Δ) ?_).trans (actual_smooth_lift_width_lower hU Jd Jn Δ G fun _ h=>h))
  intro γ hγ
  obtain ⟨g,gd,gm,hg,hsub⟩:=hLift γ hγ
  exact ⟨_,⟨g,gd,gm,hg,rfl⟩,hsub⟩

/-- Construct the physical record data from the actual AL selected
leaf family, its measured retained parameter set, the actual
holomorphic lifts, and the genuine geometric obstacle decomposition.
No width lower assumption survives: only the physical retained
transverse mass must be certified by the AL pruning step. -/
theorem actual_record_data_of_measured {R M δ V:ℝ}{N Dmax m:ℕ}
    {q₀:ℂ→ℂ}(qd:DifferentiableOn ℂ q₀ (Bx R))(qi:InjOn q₀ (Bx R))
    (T:Set ℝ)(hT:T⊆Ioo 0 R)(hMeas:MeasurableSet T)
    (hMass:ENNReal.ofReal ((1-2*δ)*R)≤volume T)
    {X:Set ℂ}(hX:IsOpen X){J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J X)(Jn:∀z∈X,deriv J z≠0)
    {U:Set ℂ}{Q q:ℂ→ℂ}(H:PhysicalRect R U Q q)
    (Γ G C:Set (Curve Ipar ℂ))(A:Fin N→Set (Curve Ipar ℂ))
    (hLift:∀γ∈leafFamily qd T hT,
      ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar X),
        smoothCurve g gd.continuousOn∈G∧
          Subcurve γ (smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm)))
    (hPaths:∀γ∈G,SeriesMetricPath Γ U Q R γ)
    (hA:∀i,Nonempty (PhysicalSide M Dmax m (A i)))
    (hC:width volume C≤ENNReal.ofReal (V*(M+1)))
    (hΓ:∀γ∈Γ,∃ℓ∈C∪⋃i,A i,Subcurve γ ℓ):
    Nonempty (RecordData R M δ N Dmax m V):=
  ⟨⟨U,Q,q,H,Γ,G,hMass.trans (actual_measured_family_lift_lower qd qi T hT hMeas hX Jd Jn G hLift),
    hPaths,C,A,hA,hC,hΓ⟩⟩

end GeneralMultibrot.ActualDLMeasuredRecord
