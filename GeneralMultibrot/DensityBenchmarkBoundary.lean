/- Exact benchmark wording for the independently checkable frontier part only. -/
module
public import GeneralMultibrot.DensityBoundaryCenters
public import GeneralMultibrot.DensityBenchmarkAdapter
@[expose] public section
open Set Topology
namespace Mandelbrot

theorem density_of_hyperbolicity_frontier_general_exponent {n : ℕ} (hn : 2 ≤ n) :
    frontier (multibrotSet n) ⊆ closure {c | ∃ m z,
      IsAttractingCycle (fun z ↦ z ^ n + c) m z} := by
  rw [density_multibrotSet_eq_project n, density_attracting_locus_eq n]
  exact GeneralMultibrot.DensityBoundaryCenters.frontier_subset_closure_hyperbolic hn

end Mandelbrot
