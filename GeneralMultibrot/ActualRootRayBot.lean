/- Private GeneralMultibrot research development.
Actual logarithmic ray chart in the general-degree ParamRays interface.
No logarithmic Böttcher coordinate existence is assumed.
-/
module
public import GeneralMultibrot.ActualMovingDepthFamily
public import GeneralMultibrot.UnboundedActualCollarGreen

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedNearRoot.Cyc (HasGreen)
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ActualLogRayAnalytic GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.PrimitiveHullInversion
namespace GeneralMultibrot.ParamRays
set_option maxHeartbeats 700000
variable [Deg : CuspDegree]

def dp (ϑ τ : ℝ) : ℂ := (((Deg.d:ℝ)^(-τ):ℝ):ℂ)+2*π*I*ϑ

theorem dp_re (ϑ τ : ℝ) : (dp ϑ τ).re=(Deg.d:ℝ)^(-τ) := by simp [dp]

theorem dp_mul (ϑ τ : ℝ) (N : ℕ) :
    (Deg.d:ℂ)^N*dp ϑ τ=dp ((Deg.d:ℝ)^N*ϑ) (τ-N) := by
  have h : (Deg.d:ℝ)^(-(τ-N))=(Deg.d:ℝ)^N*(Deg.d:ℝ)^(-τ) := by
    rw [show -(τ-(N:ℝ))=(N:ℝ)+ -τ by ring,Real.rpow_add (by exact_mod_cast (show 0<Deg.d by have := Deg.hd;omega)),Real.rpow_natCast]
  rw [dp,dp,h];push_cast;ring

theorem dp_add_int (ϑ τ : ℝ) (m : ℤ) : dp (ϑ+m) τ=dp ϑ τ+m*(2*π*I) := by
  rw [dp,dp];push_cast;ring

theorem dp_cont (ϑ : ℝ) : Continuous (dp ϑ) := by
  unfold dp
  have hh : Continuous fun q : ℝ => (Deg.d:ℝ)^(-q) :=
    (Real.continuous_const_rpow (by exact_mod_cast (show Deg.d≠0 by have:=Deg.hd;omega))).comp continuous_neg
  fun_prop

structure Bot (c : ℂ) (B : ℂ → ℂ) (G : ℂ → ℝ) : Prop where
  diff : DifferentiableOn ℂ B {ζ | G 0<ζ.re}
  sq : ∀ ζ : ℂ,G 0<ζ.re→criticalIter Deg.d c (B ζ)=B ((Deg.d:ℂ)*ζ)
  per : ∀ ζ : ℂ,G 0<ζ.re→B (ζ+2*π*I)=B ζ
  inj : ∀ ζ ζ' : ℂ,G 0<ζ.re→G 0<ζ'.re→B ζ=B ζ'→∃ m : ℤ,ζ'=ζ+m*(2*π*I)
  green : ∀ ζ : ℂ,G 0<ζ.re→G (B ζ)=ζ.re
  lim : ∀ z,HasGreen c z (G z)

/-- Actual Bot, using the canonical globally normalized exterior chart. -/
theorem actual_bot (c : ℂ) :
    Bot c (logRay Deg.d Deg.hd c) (greenPotential Deg.d c) := by
  refine ⟨?_,?_,?_,?_,?_,fun _=>rfl⟩
  · exact logRay_differentiableOn Deg.hd (isOpen_lt continuous_const continuous_re)
      (c:=fun _=>c) (ζ:=id) (differentiableOn_const c) differentiableOn_id (fun _ h=>h)
  · intro ζ h
    simpa using logRay_iterate Deg.hd h 1
  · intro ζ h
    unfold logRay
    rw [show ζ+2*π*I=ζ+(2*π*I) by ring,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  · intro ζ ζ' h h' he
    have he' : Complex.exp ζ'=Complex.exp ζ := by
      rw [←logRay_coordinate Deg.hd h',←he,logRay_coordinate Deg.hd h]
    exact Complex.exp_eq_exp_iff_exists_int.1 he'
  · exact fun ζ h=>logRay_potential Deg.hd h

end GeneralMultibrot.ParamRays
