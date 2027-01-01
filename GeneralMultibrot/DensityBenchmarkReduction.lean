/-
Complete benchmark-form density reduction. This intermediate theorem explicitly
takes the two precise, separately proved inputs of the released dispatcher:
local connectivity and finite-cut rigidity at actual repelling boundary points.
The final DensityProof module discharges both; this file is independent of its
large import graph.
-/
module
public import GeneralMultibrot.DensityReduction
public import GeneralMultibrot.DensityBenchmarkAdapter

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Bornology
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.DensityBoundaryCenters

namespace GeneralMultibrot

theorem multibrotSet_subset_closure_hyperbolicLocus_of_boundary_rigidity
    {d : ℕ} (hd : 2 ≤ d)
    (hLC : LocallyConnectedSpace (multibrotSet d))
    (hSep : ∀ a b : ℂ, a ∈ RepellingInfinite d → b ∈ RepellingInfinite d →
      a ∈ frontier (multibrotSet d) → b ∈ frontier (multibrotSet d) →
      Indistinguishable d a b → a = b) :
    multibrotSet d ⊆ closure (hyperbolicLocus d) := by
  intro c hc
  by_cases hi : c ∈ interior (multibrotSet d)
  · exact subset_closure
      (interior_multibrotSet_subset_hyperbolicLocus_of_boundary_rigidity hd hLC hSep hi)
  · exact frontier_subset_closure_hyperbolic hd ⟨subset_closure hc, hi⟩

end GeneralMultibrot

namespace Mandelbrot

theorem density_of_hyperbolicity_of_boundary_rigidity {n : ℕ} (hn : 2 ≤ n)
    (hLC : LocallyConnectedSpace (GeneralMultibrot.multibrotSet n))
    (hSep : ∀ a b : ℂ, a ∈ RepellingInfinite n → b ∈ RepellingInfinite n →
      a ∈ frontier (GeneralMultibrot.multibrotSet n) →
      b ∈ frontier (GeneralMultibrot.multibrotSet n) →
      Indistinguishable n a b → a = b) :
    multibrotSet n ⊆ closure {c | ∃ m z, IsAttractingCycle (fun z ↦ z ^ n + c) m z} := by
  rw [density_multibrotSet_eq_project n, density_attracting_locus_eq n]
  exact GeneralMultibrot.multibrotSet_subset_closure_hyperbolicLocus_of_boundary_rigidity
    hn hLC hSep

end Mandelbrot
