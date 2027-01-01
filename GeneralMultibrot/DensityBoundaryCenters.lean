/-
Direct target bridge from the released unconditional boundary-center theorem.
No local-connectivity or hyperbolicity density assumption.
-/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryCenterDensity
public import GeneralMultibrot.HyperbolicComponents

@[expose] public section
noncomputable section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBoundaryCenterDensity

namespace GeneralMultibrot.DensityBoundaryCenters

theorem centerReturn_mem_hyperbolic {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : ∃ n : ℕ, 0 < n ∧ criticalOrbit d c n = 0) :
    c ∈ hyperbolicLocus d := by
  obtain ⟨n, hn, hret⟩ := hc
  refine ⟨n, 0, ⟨hn, by simpa only [orbitPoint_at_critical] using hret⟩, ?_⟩
  rw [(cycleMultiplier_eq_zero_iff hd c 0 n).2 ⟨0, hn, orbitPoint_zero d c 0⟩, norm_zero]
  norm_num

theorem frontier_subset_closure_hyperbolic {d : ℕ} (hd : 2 ≤ d) :
    frontier (multibrotSet d) ⊆ closure (hyperbolicLocus d) := by
  intro c hc
  exact closure_mono (fun _ h => centerReturn_mem_hyperbolic hd h)
    (actual_boundary_centers_dense hd hc)

end GeneralMultibrot.DensityBoundaryCenters
