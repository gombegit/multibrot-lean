/-
Private general-degree Multibrot DL-wave metric core. Literal
smooth physical conformal leaves have exact selected transverse
width, with no finite-family/regularity assumption.
-/
module
public import GeneralMultibrot.ActualMeasuredVerticalWidth
public import GeneralMultibrot.SmoothPhysicalOverflow

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.PhysicalHolomorphicWidth (scale)
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.CanonicalQuadCore (bx_pt)
noncomputable section
namespace GeneralMultibrot.ActualDLVerticalMeasure
set_option maxHeartbeats 1600000
abbrev Ipar:=Ioo (0:ℝ) 1

def line (x:ℝ):ℝ→ℂ:=fun t=>(x:ℂ)+t*Complex.I
lemma line_d (x:ℝ):Differentiable ℝ (line x):=by unfold line;fun_prop
lemma line_maps {K x:ℝ}(hx:x∈Ioo 0 K):MapsTo (line x) Ipar (Bx K):=
  fun t ht=>bx_pt hx ht
lemma line_deriv (x t:ℝ):deriv (line x) t=Complex.I:=by
  have hd:HasDerivAt (line x) ((1:ℂ)*Complex.I) t:=((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (x:ℂ)
  simpa using hd.deriv

def leafFamily {K:ℝ}{q:ℂ→ℂ}(qd:DifferentiableOn ℂ q (Bx K))
    (A:Set ℝ)(hA:A⊆Ioo 0 K):Set (Curve Ipar ℂ):=
  {γ|∃x∈A,∃hx:x∈Ioo 0 K,
    γ=smoothCurve (q∘line x) (qd.continuousOn.comp (line_d x).continuous.continuousOn (line_maps hx))}

/-- Exact equality of actual smooth leaf with the true projected
unit-speed vertical leaf in the checked conformal width theorem. -/
theorem actual_smooth_leaf_width {K:ℝ}{q:ℂ→ℂ}
    (qd:DifferentiableOn ℂ q (Bx K))(qi:InjOn q (Bx K))
    (A:Set ℝ)(hA:A⊆Ioo 0 K)(hAm:MeasurableSet A):
    width volume (leafFamily qd A hA)=volume A:=by
  let U:=Bx K
  have hU:IsOpen U:=isOpen_Bx K
  let hp:Continuous (fun z:U=>q z):=continuousOn_iff_continuous_domRestrict.mp qd.continuousOn
  let Γ:=ActualMeasuredVerticalWidth.verticalFamily A hA
  have he:project hp '' (scaleCurve (fun z:U=>scale q z) '' Γ)=leafFamily qd A hA:=by
    ext γ
    have hV(x:ℝ)(hx:x∈Ioo 0 K):smoothCurveIn (line x) (line_d x).continuous.continuousOn (line_maps hx)=
        ActualMeasuredVerticalWidth.verticalCurve x hx:=by
      unfold smoothCurveIn ActualMeasuredVerticalWidth.verticalCurve
      congr 1
      change (volume.comap (Subtype.val:Ipar→ℝ)).withDensity (fun t=>‖deriv (line x) t‖ₑ)=_
      simp_rw [line_deriv]
      have hI:‖Complex.I‖ₑ=1:=by rw [←ofReal_norm,norm_I,ENNReal.ofReal_one]
      simp [hI]
    constructor
    · rintro ⟨β,⟨α,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
      refine ⟨x,hx,hA hx,?_⟩
      rw [←hV x (hA hx),smooth_projection_scale hU qd hp (line_d x).differentiableOn (line_maps (hA hx))]
    · rintro ⟨x,hx,hx',rfl⟩
      refine ⟨_,⟨ActualMeasuredVerticalWidth.verticalCurve x (hA hx),⟨x,hx,rfl⟩,rfl⟩,?_⟩
      rw [←hV x (hA hx),smooth_projection_scale hU qd hp (line_d x).differentiableOn (line_maps (hA hx))]
  rw [←he]
  exact ActualMeasuredVerticalWidth.actual_embedded_measured_vertical_width qd qi A hA hAm

end GeneralMultibrot.ActualDLVerticalMeasure
