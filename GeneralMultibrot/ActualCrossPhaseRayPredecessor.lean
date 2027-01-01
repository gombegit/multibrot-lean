/- Every actual landing access of a repelling next-phase divider
has its genuine predecessor at the prescribed preceding divider.
The full iterate ray/preimage correspondence is used; no arbitrary
choice of a d-th root angle or inherited degree-two assumption. -/
module
public import GeneralMultibrot.ActualMarkedRaySheet
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.RepellingLandingMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualMarkedRaySheet GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_cross_phase_ray_predecessor {d t n:ℕ}(hd:2≤d)(hn:0<n)
    {c a₀ a₁:ℂ}(hc:c∈RepellingInfinite d)
    (ha:(criticalIter d c)^[t] a₀=a₁)(hPer:orbitPoint d c a₁ n=a₁)
    {θ:ℝ}(hθ:θ∈landingAngles d hd c a₁):
    ∃α∈landingAngles d hd c a₀,phaseAngle ((d:ℝ)^t*α)=phaseAngle θ:=by
  have hNo:∀j,criticalOrbit d c j≠a₁:=
    critical_orbit_cannot_meet_preperiodic (m:=0) hc hn (by simpa using hPer)
  have hCV:a₁∉criticalValueSet d c t:=not_mem_criticalValueSet_iff.2 (fun j _ _=>Ne.symm (hNo j))
  obtain ⟨e,hE⟩:=exact_iterate_landing_preimages hd (globalChart d hd) hc.1 (norm_phaseAngle θ) t hCV hθ
  let v:{z:ℂ//(criticalIter d c)^[t] z=a₁}:=⟨a₀,ha⟩
  let u:=e.symm v
  have hu:‖(u:ℂ)‖=1:=by
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num: (0:ℝ)≤1) (show d^t≠0 by positivity)).mp
    rw[←norm_pow,u.2,norm_phaseAngle,one_pow]
  obtain ⟨α,hα⟩:=exists_real_angle hu
  have hαland:α∈landingAngles d hd c a₀:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle α)) (𝓝[>] 0) (𝓝 a₀)
    rw[hα]
    have h:=hE u
    have hEq:(e u:ℂ)=a₀:=congrArg Subtype.val (e.apply_symm_apply v)
    rwa[hEq] at h
  refine ⟨α,hαland,?_⟩
  rw[show (d:ℝ)^t=((d^t:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,hα,u.2]

end GeneralMultibrot.ActualNormalizedFilledEnd
