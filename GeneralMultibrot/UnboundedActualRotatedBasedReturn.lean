/- The full actual marked center phase family can be rotated
simultaneously by any fixed internal direction. This selects the old
common vertex without imposing a degree-two uniqueness assumption. -/
module
public import GeneralMultibrot.UnboundedActualBasedReturn

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.UnboundedActualBasedReturn GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedCuspTheory (Univ)
namespace GeneralMultibrot.UnboundedActualRotatedBasedReturn
set_option maxHeartbeats 1000000

lemma rotation_bij_ball {ω:ℂ} (hω:‖ω‖=1):BijOn (fun z:ℂ=>ω*z) (ball 0 1) (ball 0 1):=by
  have h0:ω≠0:=norm_pos_iff.mp (by rw [hω];exact one_pos)
  refine ⟨fun z hz=>?_,fun x hx y hy he=>mul_left_cancel₀ h0 he,fun y hy=>?_⟩
  · rw [mem_ball_zero_iff,norm_mul,hω,one_mul];exact mem_ball_zero_iff.mp hz
  · refine ⟨y/ω,?_ ,?_⟩
    · rw [mem_ball_zero_iff,norm_div,hω,div_one];exact mem_ball_zero_iff.mp hy
    · field_simp
lemma rotation_bij_closed {ω:ℂ} (hω:‖ω‖=1):BijOn (fun z:ℂ=>ω*z) (closedBall 0 1) (closedBall 0 1):=by
  have h0:ω≠0:=norm_pos_iff.mp (by rw [hω];exact one_pos)
  refine ⟨fun z hz=>?_,fun x hx y hy he=>mul_left_cancel₀ h0 he,fun y hy=>?_⟩
  · rw [mem_closedBall_zero_iff,norm_mul,hω,one_mul];exact mem_closedBall_zero_iff.mp hz
  · refine ⟨y/ω,?_ ,?_⟩
    · rw [mem_closedBall_zero_iff,norm_div,hω,div_one];exact mem_closedBall_zero_iff.mp hy
    · field_simp

/-- Every fixed internal direction gives a coherent physical phase
marking by simultaneous rotation, all d≥2. -/
def rotated_family {d p:ℕ} {c:ℂ} (G:MarkedPhaseFamily d p c) {ω:ℂ}
    (hω:‖ω‖=1) (hFix:ω^d=ω):MarkedPhaseFamily d p c where
  H i z:=G.H i (ω*z)
  chart i hi:=by
    obtain ⟨C,hC⟩:=G.chart i hi
    let D:ClosedPhaseChart (FatouComponentCover.fatouComponent d c ((criticalIter d c)^[i] 0)) ((criticalIter d c)^[i] 0):=
      ⟨fun z=>C.H (ω*z),C.cont.comp (by fun_prop) (rotation_bij_closed hω).mapsTo,
       C.holo.comp (by fun_prop) (rotation_bij_ball hω).mapsTo,C.bijInner.comp (rotation_bij_ball hω),
       C.bijClosed.comp (rotation_bij_closed hω),by rw [mul_zero,C.base]⟩
    exact ⟨D,by funext z;change G.H i (ω*z)=C.H (ω*z);rw [hC]⟩
  periodic:=by funext z;exact congrFun G.periodic (ω*z)
  critical u hu:=by
    change criticalIter d c (G.H 0 (ω*u))=G.H 1 (ω*u^d)
    rw [G.critical (ω*u) ((rotation_bij_closed hω).mapsTo hu),mul_pow,hFix]
  step i hi u hu:=G.step i hi _ ((rotation_bij_closed hω).mapsTo hu)

/-- Exact actual based inverse return and d-fold arm rescaling at any
selected fixed internal direction, in particular the actual shared
satellite alpha boundary mark. -/
theorem actual_rotated_based_return {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p) {ω:ℂ} (hω:‖ω‖=1) (hFix:ω^d=ω)
    {P:ℂ→ℂ} (hP:Univ (centerMarks d c)ᶜ P) (h0:P 0=G.H j ω):
    ∃ R A:ℂ→ℂ,DifferentiableOn ℂ R (ball 0 1) ∧ MapsTo R (ball 0 1) (ball 0 1) ∧ R 0=0 ∧
      deriv R 0*cycleMultiplier d c (G.H j ω) p=1 ∧ ContinuousOn A H ∧ (∀ y∈H,‖A y‖<1) ∧
      (∀ y∈H,P (A y)=G.H j (ω*exp (-y))) ∧ A 0=0 ∧
      ∀ y∈H,R (A y)=A (y/(d:ℂ)):=by
  have h:=actual_center_based_return hd hc (rotated_family G hω hFix) hj hP (by simpa [rotated_family] using h0)
  simpa [rotated_family] using h

end GeneralMultibrot.UnboundedActualRotatedBasedReturn
