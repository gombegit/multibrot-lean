module

public import GeneralMultibrot.PullbackTailPersistence
public import GeneralMultibrot.PostcriticalIntegral

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.RepellingRayContinuation GeneralMultibrot.PeriodicRaySnail
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.MisiurewiczParameterAccess GeneralMultibrot.PullbackTailPersistence
open GeneralMultibrot.PostcriticalIntegral GeneralMultibrot.ActualPeriodicParameterLanding

namespace GeneralMultibrot.PostcriticalPhaseCorrespondence

set_option maxHeartbeats 1000000

/-- For actual postcritically finite parameters, a rational dynamical
ray's eventual periodic landing must be repelling, since the alternative
multiplier-one return is impossible by algebraic integrality. -/
theorem postcritical_periodic_landing_repelling {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
    {c u w : ℂ} (hc : c∈multibrotSet d) (hu : ‖u‖=1) (hphase : u^(d^n)=u)
    (hfix : orbitPoint d c w n=w)
    (hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 w))
    (hpcf : ∃ k l : ℕ,k<l ∧ orbitPoint d c c k=orbitPoint d c c l) :
    1<‖cycleMultiplier d c w n‖ := by
  obtain ⟨k,l,hkl,he⟩ := hpcf
  rcases periodic_ray_snail hd C hc hu hn hphase hland with h|h
  · rw [deriv_iterate_eq_cycleMultiplier] at h
    exact False.elim (parabolic_critical_orbit_no_repetition hd hn hfix h hkl he)
  · rwa [deriv_iterate_eq_cycleMultiplier] at h

/-- A critical value on the true Julia frontier has no critical point
in its forward orbit. If it did, the critical value itself would be
periodic with multiplier zero and hence interior. -/
theorem julia_critical_value_noncritical_chain {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈frontier (filledJuliaSet d c)) (m : ℕ) :
    cycleMultiplier d c c m≠0 := by
  intro he
  obtain ⟨j,hj,hzero⟩ := (cycleMultiplier_eq_zero_iff hd c c m).1 he
  have hfix : orbitPoint d c c (j+1)=c := by
    rw [orbitPoint_succ,hzero,zero_pow (by omega : d≠0),zero_add]
  have hm0 : cycleMultiplier d c c (j+1)=0 :=
    (cycleMultiplier_eq_zero_iff hd c c (j+1)).2 ⟨j,by omega,hzero⟩
  have hin := attracting_point_interior_filled hd (show PeriodicPointOfPeriod d c c (j+1) from ⟨by omega,hfix⟩)
    (show ‖cycleMultiplier d c c (j+1)‖<1 by rw [hm0,norm_zero]; norm_num)
  exact Set.disjoint_left.1 disjoint_interior_frontier hin hc

/-- Exact same-phase correspondence at actual postcritically finite
parameters, in both directions, for every eventual-periodic phase.
The parameter-to-dynamical direction uses arbitrary critical preimage
tail persistence, not a hidden simple-root assumption. -/
theorem postcritical_phase_correspondence {d m n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c u : ℂ} (hc : c∈multibrotSet d) (hu : ‖u‖=1)
    (hphase : (u^(d^m))^(d^n)=u^(d^m))
    (hpcf : ∃ k l : ℕ,k<l ∧ orbitPoint d c c k=orbitPoint d c c l) :
    Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) u) (𝓝[>] 0) (𝓝 c) ↔
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 c) := by
  let C := globalChart d hd
  let E := canonicalExteriorData d hd
  let χ := fun p : ℂ × ℂ=>globalChi d hd p.1 p.2
  let φ := fun p : ℂ × ℂ=>globalPhi d hd p.1 p.2
  have hv : ‖u^(d^m)‖=1 := by rw [norm_pow,hu,one_pow]
  obtain ⟨w,hfix,_,hwland⟩ := periodic_ray_lands hd C hc hv hn hphase
  have hrep := postcritical_periodic_landing_repelling hd hn C hc hv hphase hfix hwland hpcf
  obtain ⟨z,hz,hzJ,hzland⟩ := ray_landing_pullback_iterate hd C hc hu m hwland
  have htail := periodic_ray_persistent_tail hd C hc hv hn hphase hfix hrep hwland
  have hpre := pullback_persistent_tail hd C hc hu (show orbitPoint d c z m=w from hz) hzland htail
  constructor
  · intro hland
    have hphase' : c∈closure (phaseParameters d φ u) := by
      apply mem_closure_of_tendsto hland
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact actual_parameter_ray_in_phase hd E (canonicalExteriorData_eq d hd) hu ht
    have he := phase_cluster_eq_of_persistent_tail hd C hc hu hphase' hpre
    exact he.symm ▸ hzland
  · intro hland
    have he : z=c := tendsto_nhds_unique hzland hland
    have hm := julia_critical_value_noncritical_chain hd (he ▸ hzJ) m
    have hz' : orbitPoint d c c m=w := he ▸ hz
    exact actual_critical_value_parameter_ray_lands hd hn hc hu hphase hz' hm hfix hrep hland hwland

end GeneralMultibrot.PostcriticalPhaseCorrespondence
