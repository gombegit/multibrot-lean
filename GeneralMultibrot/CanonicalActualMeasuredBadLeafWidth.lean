/-
Private general-degree Multibrot AL5.4/8.1. Actual measured leaf
mass is bounded by geometric physical width estimates through
a genuine (possibly nonproper or infinite-sheeted) holomorphic
immersion. Both the canonical leaf's original transverse
measure and its original derivative speed are retained.
-/
module
public import GeneralMultibrot.CanonicalActualLeafMassWidth
public import GeneralMultibrot.CanonicalActualUnitFlow
public import GeneralMultibrot.PhysicalHolomorphicWidth
public import GeneralMultibrot.ActualSmoothSubsegmentLength

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.PhysicalHolomorphicWidth
open GeneralMultibrot.HolomorphicImmersionArea GeneralMultibrot.LocalPathWidthTransfer
noncomputable section
namespace GeneralMultibrot.CanonicalActualMeasuredBadLeafWidth
set_option maxHeartbeats 1800000
local notation "Ipar" => Ioo (0:ℝ) 1

variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable {H:Sys Y N P h}{m:ℕ}{a:Fin m→Arc P h}

def leaf (D:MeasuredCanonicalFamily H a)(ell:Fin m×ℝ):ℝ→ℂ:=
  fun t=>D.q ell.1 ((ell.2:ℂ)+(t:ℂ)*Complex.I)

theorem actual_leaf_differentiable (D:MeasuredCanonicalFamily H a)
    {ell:Fin m×ℝ}(he:ell∈Lv D.X):DifferentiableOn ℝ (leaf D ell) Ipar:=by
  have hPt : MapsTo (fun t:ℝ=>(ell.2:ℂ)+(t:ℂ)*Complex.I) Ipar (Bx (D.X ell.1)):=
    fun t ht=>CanonicalQuadCore.bx_pt he ht
  exact ((D.rect.hol ell.1).restrictScalars ℝ).comp (by fun_prop) hPt

theorem actual_leaf_deriv (D:MeasuredCanonicalFamily H a)
    {ell:Fin m×ℝ}(he:ell∈Lv D.X){t:ℝ}(ht:t∈Ipar):
    deriv (leaf D ell) t=deriv (D.q ell.1) ((ell.2:ℂ)+(t:ℂ)*Complex.I)*Complex.I:=by
  let z:ℝ→ℂ:=fun u=>(ell.2:ℂ)+(u:ℂ)*Complex.I
  have hz:z t∈Bx (D.X ell.1):=CanonicalQuadCore.bx_pt he ht
  have hDz:HasDerivAt z Complex.I t:=by
    simpa [z] using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=t)).mul_const Complex.I).const_add (ell.2:ℂ)
  have htD:=((D.rect.hol ell.1).differentiableAt ((isOpen_Bx _).mem_nhds hz)).hasDerivAt.scomp t hDz |>.deriv
  change deriv (D.q ell.1 ∘ z) t=deriv (D.q ell.1) (z t)*I
  rw [htD,smul_eq_mul,mul_comm]

/-- Exact actual unit-flow leaf mass bounded by all smooth
physical leaf curves; no assumed measurability of E. -/
theorem actual_measured_leaf_mass_le_width (D:MeasuredCanonicalFamily H a)
    (E:Set (Fin m×ℝ))(hE:E⊆Lv D.X)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀ell (he:ell∈E),smoothCurve (leaf D ell) (actual_leaf_differentiable D (hE he)).continuousOn∈Γ):
    lm D.X E≤width volume Γ:=by
  obtain ⟨F,hPos,hSpeed⟩:=D.actual_unit_physical_flow
  apply F.actual_leaf_mass_le_width E Γ
  intro ell he
  let γ:=smoothCurve (leaf D ell) (actual_leaf_differentiable D (hE he)).continuousOn
  have hγ:∀ t:Ipar,γ.path t=F.pos (ell,t):=fun t=>(hPos ell (hE he) t t.2).symm
  refine ⟨γ.path,hγ,?_⟩
  have hEq:F.actualFlowCurve ell γ.path=γ:=by
    change Curve.mk γ.path ((volume.comap (Subtype.val:Ipar→ℝ)).withDensity (fun t=>F.speed (ell,t)))=
      Curve.mk γ.path ((volume.comap (Subtype.val:Ipar→ℝ)).withDensity (fun t=>‖deriv (leaf D ell) t‖ₑ))
    congr 1;congr 1;funext t
    rw [hSpeed ell (hE he) t t.2,actual_leaf_deriv D (hE he) t.2]
    rw [enorm_mul,show ‖Complex.I‖ₑ=1 by rw [←ofReal_norm,Complex.norm_I,ENNReal.ofReal_one],mul_one]
  rw [hEq]
  exact hΓ ell he

/-- If every selected true canonical leaf contains the projected
physical piece of a genuine smooth family in an actual holomorphic
lift surface, its transverse mass is bounded by that physical
family's width. This is true W3 with no finite global multiplicity
bound on the inclusion. -/
theorem actual_measured_bad_leaf_overflow {V:Set ℂ}[PolishSpace V](hV:IsOpen V)
    {f:ℂ→ℂ}(fd:DifferentiableOn ℂ f V)(fc:Continuous (fun z:V=>f z))
    (fn:locallyInjective (fun z:V=>f z))(D:MeasuredCanonicalFamily H a)
    (E:Set (Fin m×ℝ))(hE:E⊆Lv D.X)(Γ':Set (Curve Ipar V))
    (hΓ:∀ell (he:ell∈E),∃β∈Γ',Subcurve
      (smoothCurve (leaf D ell) (actual_leaf_differentiable D (hE he)).continuousOn)
      (project fc (scaleCurve (fun z=>scale f z) β))):
    lm D.X E≤width (physicalArea V) Γ':=by
  classical
  let Γ:Set (Curve Ipar ℂ):={γ|∃ell:Fin m×ℝ,∃he:ell∈E,
    γ=smoothCurve (leaf D ell) (actual_leaf_differentiable D (hE he)).continuousOn}
  refine (actual_measured_leaf_mass_le_width D E hE Γ (fun ell he=>⟨ell,he,rfl⟩)).trans ?_
  apply actual_holomorphic_overflow_width hV fd fc fn Γ Γ'
  intro γ hγ
  obtain ⟨ell,he,rfl⟩:=hγ
  exact hΓ ell he

end GeneralMultibrot.CanonicalActualMeasuredBadLeafWidth
