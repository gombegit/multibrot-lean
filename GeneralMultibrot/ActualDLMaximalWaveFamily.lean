/-
Private general-degree Multibrot. The actual maximal marked wave
family is constructed from the genuine initial analytic lift
locus. Every core leaf overflows one literal normalized physical
source prefix. All transverse width survives maximal truncation.
-/
module
public import GeneralMultibrot.ActualDLMaximalLiftCurves
public import GeneralMultibrot.ActualDLMeasuredRecord

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory Metric
open scoped ENNReal
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualDLVerticalMeasure
open GeneralMultibrot.ActualDLMeasuredRecord
noncomputable section
namespace GeneralMultibrot.ActualDLMaximalInitialLift
set_option maxHeartbeats 1800000
local notation "Ipar" => Ioo (0:ℝ) 1
variable {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}(A:MarkedInitialLift B q f D)

/-- Literal maximal marked curve family, no arbitrary collection
of chosen unrelated source curves. -/
def maximalFamily:Set (Curve Ipar ℂ):=
  {β|∃x∈Ioo (0:ℝ) B,∃τ:ℝ,0<τ∧τ≤1∧fiber A x=Ioo 0 τ∧
    ∃gd:DifferentiableOn ℝ (normalizedLift A x τ) Ipar,
      β=smoothCurve (normalizedLift A x τ) gd.continuousOn}

/-- Exact full target-leaf overflow by actual maximal physical
prefix, for all initially accessible leaves. -/
theorem actual_maximal_family_overflows (T:Set ℝ)(hT:T⊆Ioo 0 B)
    (hLow:∀x∈T,(fiber A x).Nonempty):
    ∀γ∈leafFamily A.qdiff T hT,
      ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar D),
        smoothCurve g gd.continuousOn∈maximalFamily A∧
        Subcurve γ (smoothCurve (f∘g) (A.fdiff.continuousOn.comp gd.continuousOn gm)):=by
  intro γ hγ
  obtain ⟨x,hx,hxB,rfl⟩:=hγ
  obtain ⟨τ,hτ,hτ1,hInt,gd,gm,hRel,hSub,_⟩:=actual_maximal_normalized_lift A hxB (hLow x hx)
  exact ⟨normalizedLift A x τ,gd,gm,⟨x,hxB,τ,hτ,hτ1,hInt,gd,rfl⟩,
    by convert hSub using 1 <;> rfl⟩

/-- Genuine maximal family preserves any transverse mass of the
actual embedded target chart, including the full K−4 core family. -/
theorem actual_maximal_family_width_lower (qi:InjOn q (Bx B))(T:Set ℝ)(hT:T⊆Ioo 0 B)
    (hTm:MeasurableSet T)(hLow:∀x∈T,(fiber A x).Nonempty):
    volume T≤width volume (maximalFamily A):=
  actual_measured_family_lift_lower A.qdiff qi T hT hTm A.Dopen A.fdiff A.fregular
    (maximalFamily A) (actual_maximal_family_overflows A T hT hLow)

/-- Full actual low-collar family produces every core leaf's
physical maximal lift data, hence full width (no point-boundary
landing or complete-lift assumption). -/
theorem actual_full_maximal_family_width_lower (qi:InjOn q (Bx B))
    (hLow:∀x∈Ioo (0:ℝ) B,∃ε:ℝ,0<ε∧∃s∈Ioo (0:ℝ) 1,
      ∀x'∈ball x ε,∀t∈Ioc 0 s,linePt x' t∈A.L):
    ENNReal.ofReal B≤width volume (maximalFamily A):=by
  have h:=actual_maximal_family_width_lower A qi (Ioo 0 B) Subset.rfl measurableSet_Ioo
    (fun x hx=>actual_seed_nonempty A x hx (hLow x hx))
  simpa only [Real.volume_Ioo,sub_zero] using h

end GeneralMultibrot.ActualDLMaximalInitialLift
