/-
Every genuine physical Subcurve survives exact conformal speed
scaling and projection through a holomorphic chart. Necessary for
the original-polynomial-plane DL bridge: the selected side/gap is
initially found in an actual filled source chart, whose projection
is an immersion, not globally one-to-one.
-/
module
public import GeneralMultibrot.SmoothPhysicalOverflow
public import GeneralMultibrot.ActualDLSubcurveChain

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.PhysicalHolomorphicWidth
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1200000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Exact change of the curve's arclength metric commutes with the
true Subcurve inequality, including its pushed measure. -/
theorem actual_subcurve_scale {X:Type*}[TopologicalSpace X][MeasurableSpace X][BorelSpace X]
    {γ β:Curve Ipar X}(h:Subcurve γ β){w:X→ℝ≥0∞}(hw:Measurable w):
    Subcurve (scaleCurve w γ) (scaleCurve w β):=by
  obtain ⟨τ,hτ,hm⟩:=h
  refine ⟨τ,hτ,?_⟩
  change Measure.map τ (β.len.withDensity (w∘β.path))≤γ.len.withDensity (w∘γ.path)
  refine Measure.le_iff.mpr ?_
  intro B hB
  have ht:=τ.continuous.measurable
  rw [Measure.map_apply ht hB,withDensity_apply _ (hB.preimage ht),withDensity_apply _ hB]
  have hEq:w∘β.path=(w∘γ.path)∘τ:=by rw [hτ];rfl
  rw [hEq]
  have he:=setLIntegral_map (μ:=β.len) (f:=w∘γ.path) (g:=τ) hB
    (hw.comp γ.path.continuous.measurable) ht
  change (∫⁻ a in τ ⁻¹' B,(w∘γ.path) (τ a) ∂β.len) ≤ _
  exact he.symm.le.trans (lintegral_mono' (Measure.restrict_mono subset_rfl hm) le_rfl)

/-- Exact continuous projection after metric scaling. -/
theorem actual_subcurve_project {X Y:Type*}
    [TopologicalSpace X][PolishSpace X][MeasurableSpace X][BorelSpace X]
    [TopologicalSpace Y][T2Space Y][MeasurableSpace Y][BorelSpace Y]
    {f:X→Y}(hf:Continuous f){γ β:Curve Ipar X}(h:Subcurve γ β):
    Subcurve (project hf γ) (project hf β):=by
  obtain ⟨τ,hτ,hm⟩:=h
  refine ⟨τ,?_,hm⟩
  ext t
  change f (β.path t)=f (γ.path (τ t))
  rw [hτ]
  rfl

/-- True smooth physical subcurve relation survives the genuine
holomorphic projection. Unlike a Lipschitz bound, this keeps the
actual arclength measures exactly calibrated in both coordinates. -/
theorem actual_smooth_holomorphic_project_subcurve {U:Set ℂ}(hU:IsOpen U)
    {f:ℂ→ℂ}(fd:DifferentiableOn ℂ f U)
    {g b:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)(bd:DifferentiableOn ℝ b Ipar)
    (gm:MapsTo g Ipar U)(bm:MapsTo b Ipar U)
    (h:Subcurve (smoothCurve g gd.continuousOn) (smoothCurve b bd.continuousOn)):
    Subcurve
      (smoothCurve (f∘g) (fd.continuousOn.comp gd.continuousOn gm))
      (smoothCurve (f∘b) (fd.continuousOn.comp bd.continuousOn bm)):=by
  letI:PolishSpace U:=hU.polishSpace
  have hSub:Subcurve (smoothCurveIn g gd.continuousOn gm) (smoothCurveIn b bd.continuousOn bm):=by
    obtain ⟨τ,hτ,hm⟩:=h
    refine ⟨τ,?_,hm⟩
    ext t
    exact congrArg (fun F:C(Ipar,ℂ)=>F t) hτ
  have hScale:=actual_subcurve_scale hSub (w:=fun z:U=>scale f z)
    ((scale_measurable f).comp measurable_subtype_coe)
  have hf:Continuous (fun z:U=>f z):=continuousOn_iff_continuous_domRestrict.mp fd.continuousOn
  have hP:=actual_subcurve_project hf hScale
  rwa [smooth_projection_scale hU fd hf gd gm,smooth_projection_scale hU fd hf bd bm] at hP

end GeneralMultibrot.ActualDLRealAttachment
