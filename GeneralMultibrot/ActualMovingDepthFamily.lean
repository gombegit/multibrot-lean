/- Private GeneralMultibrot research development.
Exact all-degree moving dynamical-ray depth family, including full forward
orbit phase shift and the actual critical-potential domain.
-/
module
public import GeneralMultibrot.ActualLogRayAnalytic
public import GeneralMultibrot.ActualDynamicalRayOrder

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ActualLogRayAnalytic GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualMovingDepthFamily
set_option maxHeartbeats 600000

/-- Explicit actual forward ray iteration, in the full escaping parameter
domain where the logarithmic ray point is defined. -/
theorem logRay_iterate {d : ℕ} (hd : 2≤d) {c ζ : ℂ}
    (h : greenPotential d c 0<ζ.re) (m : ℕ) :
    (criticalIter d c)^[m] (logRay d hd c ζ)=logRay d hd c ((d^m:ℕ) * ζ) := by
  have hdom := logRay_domain hd h
  have hζ : 0<ζ.re := (greenPotential_nonneg d hd c 0).trans_lt h
  have hp : 1≤(d:ℝ)^m := one_le_pow₀ (by exact_mod_cast (by omega : 1≤d))
  have hscaled : greenPotential d c 0<(((d^m:ℕ):ℂ)*ζ).re := by
    rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Nat.cast_pow]
    exact h.trans_le (le_mul_of_one_le_left hζ.le hp)
  have hiter : (c,(criticalIter d c)^[m] (logRay d hd c ζ))∈dynamicalDomain d := by
    change greenPotential d c 0<greenPotential d c ((criticalIter d c)^[m] (logRay d hd c ζ))
    rw [greenPotential_iterate d hd,logRay_potential hd h]
    exact h.trans_le (le_mul_of_one_le_left hζ.le hp)
  have he := globalPhi_iterate d hd hdom m
  rw [logRay_coordinate hd h,←Complex.exp_nat_mul] at he
  have hi := (globalChart d hd).chi_phi _ hiter
  change globalChi d hd c (globalPhi d hd c ((criticalIter d c)^[m] (logRay d hd c ζ)))=_ at hi
  rw [he] at hi
  exact hi.symm

/-- Actual point of dynamical potential d^{-τ} and angle θ. -/
def dynamicalDepthPoint (d : ℕ) (hd : 2≤d) (c : ℂ) (θ τ : ℝ) : ℂ :=
  logRay d hd c (stripComplex ((d:ℝ)^(-τ),θ))

theorem depthPoint_green {d : ℕ} (hd : 2≤d) {c : ℂ} {θ τ : ℝ}
    (h : greenPotential d c 0<(d:ℝ)^(-τ)) :
    greenPotential d c (dynamicalDepthPoint d hd c θ τ)=(d:ℝ)^(-τ) :=
  logRay_potential hd h

theorem depthPoint_iterate {d : ℕ} (hd : 2≤d) {c : ℂ} {θ τ : ℝ}
    (h : greenPotential d c 0<(d:ℝ)^(-τ)) (m : ℕ) :
    (criticalIter d c)^[m] (dynamicalDepthPoint d hd c θ τ)=
      dynamicalDepthPoint d hd c ((d:ℝ)^m*θ) (τ-m) := by
  have hζ : greenPotential d c 0 < (stripComplex ((d:ℝ)^(-τ),θ)).re := h
  unfold dynamicalDepthPoint
  rw [logRay_iterate hd hζ m]
  congr 1
  apply Complex.ext
  · rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    change ((d^m:ℕ):ℝ)*(d:ℝ)^(-τ)=(d:ℝ)^(-(τ-(m:ℝ)))
    rw [Nat.cast_pow]
    rw [show -(τ-(m:ℝ))=(m:ℝ)+(-τ) by ring,
      Real.rpow_add (by positivity : 0<(d:ℝ)),Real.rpow_natCast]
  · rw [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero]
    change ((d^m:ℕ):ℝ)*(2*Real.pi*θ)=2*Real.pi*((d:ℝ)^m*θ)
    rw [Nat.cast_pow]
    ring

/-- Physical depth readout is genuinely holomorphic on the full domain
of each fixed-depth ray in a moving parameter chart. -/
theorem depthPoint_differentiableOn {d : ℕ} (hd : 2≤d) {S : Set ℂ}
    (hS : IsOpen S) {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c S) (θ τ : ℝ)
    (h : ∀ x∈S,greenPotential d (c x) 0<(d:ℝ)^(-τ)) :
    DifferentiableOn ℂ (fun x=>dynamicalDepthPoint d hd (c x) θ τ) S :=
  logRay_differentiableOn hd hS hc (differentiableOn_const _) h

end GeneralMultibrot.ActualMovingDepthFamily
