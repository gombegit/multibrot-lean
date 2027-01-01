/-
DL5 wave mass may discard source complete leaves lacking physical
endpoint limits. The actual transverse slice has full measure
because finite actual derivative length holds almost everywhere.
No positive width is lost in this restriction.
-/
module
public import GeneralMultibrot.ActualDLWaveLiftAdapter

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDLOrderedStrip
open GeneralMultibrot.ActualDLWaveLiftAdapter
open GeneralMultibrot.ActualDLVerticalMeasure
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualDLWaveArcAssembly (actual_subcurve_family_mono)
open GeneralMultibrot.ActualDLCoreLiftWidth
noncomputable section
namespace GeneralMultibrot.ActualDLWaveAELowerWidth
set_option maxHeartbeats 1300000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- A measurable full-width set of genuine lifted leaf coordinates
can be retained from an almost-everywhere physical property. -/
theorem actual_full_measure_good_coordinates {X:ℝ}{Good:ℝ→Prop}
    (hGood:∀ᵐ x ∂volume.restrict (Ioo 0 X),Good x):
    ∃A:Set ℝ,MeasurableSet A∧A⊆Ioo 0 X∧volume A=ENNReal.ofReal X∧∀x∈A,Good x:=by
  let B:={x:ℝ|x∈Ioo 0 X∧¬Good x}
  have hB:volume B=0:=by
    refine measure_mono_null ?_ (ae_iff.mp (ae_imp_of_ae_restrict hGood))
    exact fun x hx hp=>hx.2 (hp hx.1)
  obtain ⟨N,hBN,hNm,hN⟩:=exists_measurable_superset_of_null hB
  let A:=Ioo 0 X\N
  refine ⟨A,measurableSet_Ioo.diff hNm,sdiff_subset,?_ ,?_⟩
  · change volume (Ioo 0 X\N)=ENNReal.ofReal X
    rw [measure_sdiff_null hN,Real.volume_Ioo,sub_zero]
  · intro x hx
    by_contra hn
    exact hx.2 (hBN ⟨hx.1,hn⟩)

/-- Actual complete/escaping leaf lifts with only an ae family
of retained physical endpoints still supply the FULL K-4 mass. -/
theorem actual_wave_lower_width_overflow_ae {h u v K:ℝ}{Q q:ℂ→ℂ}{X Y:ℝ→ℝ}
    (H:WaveRect h u v K Q q X Y)(hK:4<K)
    {P₀:ℂ→ℂ}(P₀d:DifferentiableOn ℂ P₀ (S h))
    (hBaseFib:∀z∈S h,∀w∈S h,P₀ z=P₀ w→∃j:ℤ,w=z+(j:ℂ))
    {U:Set ℂ}(hU:IsOpen U){J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J U)(Jn:∀z∈U,deriv J z≠0)
    (Γ:Set (Curve Ipar ℂ))
    (hLift:∀ᵐ x ∂volume.restrict (Ioo 0 (K-4)),
      ∀ hx:x∈Ioo 0 (K-4),
      ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
        smoothCurve g gd.continuousOn∈Γ∧
        Subcurve (smoothCurve (baseCoreChart P₀ q∘line x)
          ((baseCoreChart_diff H P₀d).continuousOn.comp (line_d x).continuous.continuousOn (line_maps hx)))
          (smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm))):
    ENNReal.ofReal (K-4)≤width volume Γ:=by
  obtain ⟨A,hAm,hA,hAv,hAL⟩:=actual_full_measure_good_coordinates hLift
  let Δ:Set (Curve Ipar ℂ):={β|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
    smoothCurve g gd.continuousOn∈Γ∧β=smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm)}
  have Fi:InjOn (baseCoreChart P₀ q) (Bx (K-4)):=actual_core_chart_inj H hBaseFib
  have hw:=actual_smooth_leaf_width (baseCoreChart_diff H P₀d) Fi A hA hAm
  rw [hAv] at hw
  refine hw.symm.le.trans ((actual_subcurve_family_mono (Δ:=Δ) ?_).trans
    (actual_smooth_lift_width_lower hU Jd Jn Δ Γ fun _ h=>h))
  intro γ hγ
  obtain ⟨x,hx,hx',rfl⟩:=hγ
  obtain ⟨g,gd,gm,hg,hsub⟩:=hAL x hx hx'
  exact ⟨_,⟨g,gd,gm,hg,rfl⟩,hsub⟩

end GeneralMultibrot.ActualDLWaveAELowerWidth
