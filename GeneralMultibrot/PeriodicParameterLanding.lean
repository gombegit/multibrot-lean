module

public import GeneralMultibrot.ActualPeriodicParameterLanding
public import GeneralMultibrot.PeriodicRaySnail

@[expose] public section

/-! Actual periodic parameter-ray landing in every unicritical degree.
Periodic dynamic landing, the actual snail lemma, repelling-phase
exclusion, and finite multiplier-resultant fibers are all proved in
separate modules. No local connectivity is assumed. -/

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.PeriodicParameterLanding
open ActualDynamicalBoettcher ActualParameterBoettcher
open ActualPeriodicParameterLanding PeriodicParameterExclusion

set_option maxHeartbeats 1000000

theorem periodic_phase_cluster_has_parabolic_return {d : ℕ} (hd : 2≤d) {c u : ℂ}
    (hc : c∈multibrotSet d) (hu : ‖u‖=1)
    {n : ℕ} (hn : 0<n) (hphase : u^(d^n)=u)
    (hcl : c∈closure (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u)) :
    ∃ z : ℂ,PeriodicPointOfPeriod d c z n ∧ cycleMultiplier d c z n=1 := by
  obtain ⟨z,hfix,hm,hland⟩ := periodic_phase_cluster_has_indifferent_landing hd hc hu hn hphase hcl
  have hsnail := PeriodicRaySnail.periodic_ray_snail hd (globalChart d hd) hc hu hn hphase hland
  have he : deriv ((criticalIter d c)^[n]) z = cycleMultiplier d c z n := (hasDerivAt_orbitPoint d c z n).deriv
  rw [he] at hsnail
  rcases hsnail with h|h
  · exact ⟨z,hfix,h⟩
  · rw [hm] at h
    exact False.elim (lt_irrefl _ h)

/-- Every actual periodic external parameter phase ray lands at an actual
parameter with a periodic return of multiplier one. -/
theorem actual_periodic_parameter_ray_lands {d : ℕ} (hd : 2≤d)
    (E : ParameterRaysCore.ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {u : ℂ} (hu : ‖u‖=1) {n : ℕ} (hn : 0<n) (hphase : u^(d^n)=u) :
    ∃ c : ℂ, c∈multibrotSet d ∧ (∃ z : ℂ,PeriodicPointOfPeriod d c z n ∧ cycleMultiplier d c z n=1) ∧
      Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>] 0) (𝓝 c) := by
  let S := {c : ℂ | ∃ z : ℂ,PeriodicPointOfPeriod d c z n ∧ cycleMultiplier d c z n=1}
  have hS : S.Finite := finite_parameters_of_period_multiplier hd hn 1
  have hcluster : closure (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u) ∩ multibrotSet d ⊆ S :=
    fun c hc=>periodic_phase_cluster_has_parabolic_return hd hc.2 hu hn hphase hc.1
  obtain ⟨c,hc,hland⟩ := parameter_ray_lands_of_finite_phase_cluster hd E hE hu hS hcluster
  exact ⟨c,ParameterRaysCore.ray_landing_mem hd E hu hland,hc,hland⟩

end GeneralMultibrot.PeriodicParameterLanding
