module
public import GeneralMultibrot.CenterExactMarkRayPeriod

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterInternalFixedMarks GeneralMultibrot.CenterExactMarkRayPeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder

namespace GeneralMultibrot.CenterUnsharedMarkPeriod

/-- At an actual fixed boundary mark not shared with another phase,
its period is the full center period. -/
theorem actual_unshared_mark_exact_period {d p : ℕ} (hd : 2≤d) {c x : ℂ}
    (hc : IsCenter d c p) (j : ℕ) (hj : j<p)
    (hx : x∈phaseBoundaryFixed d p c j) (hno : x∉phaseContacts d c p j) :
    ExactPeriodicPoint d c x p := by
  let g := minimalPeriod (criticalIter d c) x
  have hper : IsPeriodicPt (criticalIter d c) p x := hx.2
  have hg : 0<g := hper.minimalPeriod_pos hc.1
  have hgp : g∣p := hper.minimalPeriod_dvd
  refine ⟨hc.1,le_antisymm (Nat.le_of_dvd hc.1 hgp) ?_⟩
  by_contra! h
  have hgfix : (criticalIter d c)^[g] x=x := isPeriodicPt_minimalPeriod _ _
  have hcl : x∈closure (phaseFatou d c j) := hx.1.1
  let k := (j+g)%p
  have hk : k<p := Nat.mod_lt _ hc.1
  have hkj : k≠j := by
    intro he
    have hm : j+g=k+p*((j+g)/p) := (Nat.mod_add_div (j+g) p).symm
    rw [he] at hm
    have hmul : p*((j+g)/p)=g := by omega
    have hdvd : p∣g := ⟨_,hmul.symm⟩
    exact (not_le_of_gt h) (Nat.le_of_dvd hg hdvd)
  have hcl' : x∈closure (phaseFatou d c k) := by
    have he : x∈(criticalIter d c)^[g] '' closure (phaseFatou d c j) := ⟨x,hcl,hgfix⟩
    rw [phase_iterate_closure_image hd hc,phase_mod hc (j+g)] at he
    exact he
  exact hno ⟨hcl,k,hk,center_actual_phase_distinct hd hc hk hj hkj,hcl'⟩

/-- Every periodic external ray landing at an unshared mark has exact
angular period p. -/
theorem actual_unshared_mark_exact_ray_period {d p : ℕ} (hd : 2≤d) {c x : ℂ}
    (hc : IsCenter d c p) (j : ℕ) (hj : j<p)
    (hx : x∈phaseBoundaryFixed d p c j) (hno : x∉phaseContacts d c p j)
    {θ : ℝ} (hθ : θ∈landingAngles d hd c x) {r : ℕ} (hr : 0<r)
    (hper : phaseAngle θ^(d^r)=phaseAngle θ) :
    phaseAngle θ^(d^p)=phaseAngle θ ∧
      ∀ n : ℕ,0<n→phaseAngle θ^(d^n)=phaseAngle θ→p∣n :=
  center_exact_fixed_mark_angle_period hd hc j hj hx
    (actual_unshared_mark_exact_period hd hc j hj hx hno) hθ hr hper

end GeneralMultibrot.CenterUnsharedMarkPeriod
