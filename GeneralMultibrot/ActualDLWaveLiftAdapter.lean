/-
Private general-degree Multibrot. Actual full marked wave-width
bound with LOWER WIDTH derived from the genuine physical projected
core, using actual complete holomorphic lifts; not an assumed
abstract scalar lower bound.
-/
module
public import GeneralMultibrot.ActualDLWaveArcAssembly
public import GeneralMultibrot.ActualDLCoreLiftWidth

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualDLOrderedStrip GeneralMultibrot.ActualDLCoreLiftWidth
open GeneralMultibrot.ActualDLVerticalMeasure GeneralMultibrot.ActualDLWaveArcAssembly
noncomputable section
namespace GeneralMultibrot.ActualDLWaveLiftAdapter
set_option maxHeartbeats 2100000
abbrev Ipar:=Ioo (0:ℝ) 1
variable {h u v K:ℝ}{Q q P:ℂ→ℂ}{X Y:ℝ→ℝ}

def baseCoreChart (P q:ℂ→ℂ):ℂ→ℂ:=fun z=>P (q (z+4))

lemma baseCoreChart_diff (H:WaveRect h u v K Q q X Y)
    {P₀:ℂ→ℂ}(Pd:DifferentiableOn ℂ P₀ (S h)):
    DifferentiableOn ℂ (baseCoreChart P₀ q) (Bx (K-4)):=by
  have hShift:MapsTo (fun z:ℂ=>z+4) (Bx (K-4)) (Bx K):=by
    intro z hz
    exact ⟨⟨by simp only [add_re,show (4:ℂ).re=(4:ℝ) by norm_num];linarith [hz.1.1],
      by simp only [add_re,show (4:ℂ).re=(4:ℝ) by norm_num];linarith [hz.1.2]⟩,by simpa using hz.2⟩
  exact Pd.comp (H.rect.qd.comp (by fun_prop) hShift) (H.rect.qm.comp hShift)

/-- Actual wave lower width comes from actual projected core
leaves and their complete physical lifts in the chosen immersion.
The target projection has the true ordinary integer deck fibers. -/
theorem actual_wave_lower_width (H:WaveRect h u v K Q q X Y)(hK:4<K)
    {P₀:ℂ→ℂ}(P₀d:DifferentiableOn ℂ P₀ (S h))
    (hBaseFib:∀z∈S h,∀w∈S h,P₀ z=P₀ w→∃j:ℤ,w=z+(j:ℂ))
    {U:Set ℂ}(hU:IsOpen U){J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J U)(Jn:∀z∈U,deriv J z≠0)
    (Γ:Set (Curve Ipar ℂ))
    (hLift:∀γ∈leafFamily (baseCoreChart_diff H P₀d) (Ioo 0 (K-4)) Subset.rfl,
      ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
        smoothCurve g gd.continuousOn∈Γ∧
        γ=smoothCurve (J ∘ g) (Jd.continuousOn.comp gd.continuousOn gm)):
    ENNReal.ofReal (K-4)≤width volume Γ:=by
  have Fi:InjOn (baseCoreChart P₀ q) (Bx (K-4)):=actual_core_chart_inj H hBaseFib
  have hw:=actual_smooth_leaf_width (baseCoreChart_diff H P₀d) Fi (Ioo 0 (K-4)) Subset.rfl measurableSet_Ioo
  rw [Real.volume_Ioo,sub_zero] at hw
  rw [←hw]
  exact actual_smooth_lift_width_lower hU Jd Jn _ Γ hLift

end GeneralMultibrot.ActualDLWaveLiftAdapter

namespace GeneralMultibrot.ActualDLWaveLiftAdapter
variable {h u v K:ℝ}{Q q P:ℂ→ℂ}{X Y:ℝ→ℝ}

/-- Maximal physical lifts of the core leaves are allowed to stop
at the source boundary BEFORE the whole projected leaf has been
traversed. The actual projection of the partial lift is a literal
subcurve of the core leaf; W1 and W3 still give the lower bound.
This is essential for the vertical (escaping) wave alternative. -/
theorem actual_wave_lower_width_overflow (H:WaveRect h u v K Q q X Y)(hK:4<K)
    {P₀:ℂ→ℂ}(P₀d:DifferentiableOn ℂ P₀ (S h))
    (hBaseFib:∀z∈S h,∀w∈S h,P₀ z=P₀ w→∃j:ℤ,w=z+(j:ℂ))
    {U:Set ℂ}(hU:IsOpen U){J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J U)(Jn:∀z∈U,deriv J z≠0)
    (Γ:Set (Curve Ipar ℂ))
    (hLift:∀γ∈leafFamily (baseCoreChart_diff H P₀d) (Ioo 0 (K-4)) Subset.rfl,
      ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
        smoothCurve g gd.continuousOn∈Γ∧
        Subcurve γ (smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm))):
    ENNReal.ofReal (K-4)≤width volume Γ:=by
  let Δ:Set (Curve Ipar ℂ):={β|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
    smoothCurve g gd.continuousOn∈Γ∧β=smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm)}
  have Fi:InjOn (baseCoreChart P₀ q) (Bx (K-4)):=actual_core_chart_inj H hBaseFib
  have hw:=actual_smooth_leaf_width (baseCoreChart_diff H P₀d) Fi (Ioo 0 (K-4)) Subset.rfl measurableSet_Ioo
  rw [Real.volume_Ioo,sub_zero] at hw
  refine hw.symm.le.trans ((actual_subcurve_family_mono (Δ:=Δ) ?_).trans (actual_smooth_lift_width_lower hU Jd Jn Δ Γ fun _ h=>h))
  intro γ hγ
  obtain ⟨g,gd,gm,hg,hsub⟩:=hLift γ hγ
  exact ⟨_,⟨g,gd,gm,hg,rfl⟩,hsub⟩

end GeneralMultibrot.ActualDLWaveLiftAdapter
