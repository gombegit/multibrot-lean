module
public import GeneralMultibrot.CenterFixedMarkRayPeriod
public import GeneralMultibrot.UnbrokenPeriodicProfile

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterFixedMarkRayPeriod GeneralMultibrot.CenterInternalFixedMarks
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.CenterDynamicalLC

namespace GeneralMultibrot.CenterExactMarkRayPeriod

/-- At a true phase-fixed mark of exact orbit period p, every
periodic external phase has exact angular period p. -/
theorem center_exact_fixed_mark_angle_period {d p : ℕ} (hd : 2≤d) {c x : ℂ}
    (hc : IsCenter d c p) (j : ℕ) (hj : j<p) (hx : x∈phaseBoundaryFixed d p c j)
    (hxp : ExactPeriodicPoint d c x p) {θ : ℝ} (hθ : θ∈landingAngles d hd c x)
    {r : ℕ} (hr : 0<r) (hper : phaseAngle θ^(d^r)=phaseAngle θ) :
    phaseAngle θ^(d^p)=phaseAngle θ ∧
      ∀ n : ℕ,0<n→phaseAngle θ^(d^n)=phaseAngle θ→p∣n := by
  have hpr : IsPeriodicPt (fun z : ℂ=>z^(d^p)) r (phaseAngle θ) := by
    have he (k : ℕ) : (fun z : ℂ=>z^(d^p))^[k] (phaseAngle θ)=phaseAngle θ^(d^(p*k)) := by
      induction k with
      | zero=>simp
      | succ k ih=>rw [Function.iterate_succ_apply',ih,Nat.mul_succ,pow_add,pow_mul,← pow_mul]
    have he' (k : ℕ) : phaseAngle θ^(d^(r*k))=phaseAngle θ := by
      induction k with
      | zero=>simp
      | succ k ih=>rw [Nat.mul_succ,pow_add,pow_mul,ih,hper]
    change (fun z : ℂ=>z^(d^p))^[r] (phaseAngle θ)=phaseAngle θ
    rw [he,Nat.mul_comm,he']
  refine ⟨actual_center_fixed_mark_ray_return hd hc j hj hx hθ hr hpr,?_⟩
  intro n hn hnphase
  have hcm := (center_finite_interiority hd hc).2.2
  have hland := image_ray_lands hd (globalChart d hd) hcm (norm_phaseAngle θ) n hθ
  rw [hnphase] at hland
  have he : orbitPoint d c x n=x := tendsto_nhds_unique hland hθ
  rw [← hxp.2]
  exact (show IsPeriodicPt (criticalIter d c) n x from he).minimalPeriod_dvd

end GeneralMultibrot.CenterExactMarkRayPeriod
