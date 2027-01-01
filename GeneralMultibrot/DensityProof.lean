/-
Density of hyperbolicity: consequence of the exact boundary rigidity
established by the original final dispatcher, with independent treatment
of the entire interiors. This extension adds no new mathematical axioms.
-/
module

public import GeneralMultibrot.DensityBoundaryRigidity
public import GeneralMultibrot.DensityBenchmarkReduction
public import GeneralMultibrot.DensityBoundaryCenters
public import GeneralMultibrot.DensityHyperbolicComponents
public import GeneralMultibrot.DensityContactCountable
public import GeneralMultibrot.DensityFiniteCutInterior
public import GeneralMultibrot.DensityBenchmarkAdapter

@[expose] public section
noncomputable section

open Set Filter Topology Metric Function Bornology
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualParameterCensus
open GeneralMultibrot.PrimitiveRegulatedCore
open GeneralMultibrot.DensityContactCountable
open GeneralMultibrot.DensityFiniteCutInterior
open GeneralMultibrot.DensityBoundaryCenters

namespace GeneralMultibrot

/-- Discharge both explicit inputs of the independently checkable density reduction
using the exact released local-connectivity theorem and the exact boundary
rigidity proof it already contains. The resulting theorem has only d≥2. -/
theorem interior_multibrotSet_subset_hyperbolicLocus {d : ℕ} (hd : 2 ≤ d) :
    interior (multibrotSet d) ⊆ hyperbolicLocus d :=
  interior_multibrotSet_subset_hyperbolicLocus_of_boundary_rigidity hd
    (ActualGeneralMultibrotLocalConnectedDirect.multibrot_locallyConnected_of_two_le hd)
    (fun _ _ ha hb haB hbB hc =>
      ActualGeneralMultibrotLocalConnectedDirect.actual_boundary_repelling_pair_rigidity
        hd ha hb haB hbB hc)

/-- In every degree at least two the hyperbolic locus is precisely the
interior of the compact parameter set. -/
theorem interior_multibrotSet_eq_hyperbolicLocus {d : ℕ} (hd : 2 ≤ d) :
    interior (multibrotSet d) = hyperbolicLocus d :=
  (interior_multibrotSet_subset_hyperbolicLocus hd).antisymm
    (fun _ ha => attracting_mem_interior_multibrotSet hd ha)

/-- Density on the complete bounded-orbit Multibrot set, not merely its
frontier. -/
theorem multibrotSet_subset_closure_hyperbolicLocus {d : ℕ} (hd : 2 ≤ d) :
    multibrotSet d ⊆ closure (hyperbolicLocus d) :=
  multibrotSet_subset_closure_hyperbolicLocus_of_boundary_rigidity hd
    (ActualGeneralMultibrotLocalConnectedDirect.multibrot_locallyConnected_of_two_le hd)
    (fun _ _ ha hb haB hbB hc =>
      ActualGeneralMultibrotLocalConnectedDirect.actual_boundary_repelling_pair_rigidity
        hd ha hb haB hbB hc)

end GeneralMultibrot

section

-- Use the same normed-field elaboration as the independently stated target.
attribute [-instance] instCommCStarAlgebraComplex

namespace Mandelbrot

/-- Exact all-degree density-of-hyperbolicity target of Formal Conjectures. -/
theorem density_of_hyperbolicity_general_exponent {n : ℕ} (hn : 2 ≤ n) :
    multibrotSet n ⊆ closure {c | ∃ m z, IsAttractingCycle (fun z ↦ z ^ n + c) m z} :=
  density_of_hyperbolicity_of_boundary_rigidity hn
    (GeneralMultibrot.ActualGeneralMultibrotLocalConnectedDirect.multibrot_locallyConnected_of_two_le hn)
    (fun _ _ ha hb haB hbB hc =>
      GeneralMultibrot.ActualGeneralMultibrotLocalConnectedDirect.actual_boundary_repelling_pair_rigidity
        hn ha hb haB hbB hc)

/-- The corresponding degree-two conjecture. -/
theorem density_of_hyperbolicity :
    mandelbrotSet ⊆ closure {c | ∃ m z, IsAttractingCycle (fun z ↦ z ^ 2 + c) m z} :=
  density_of_hyperbolicity_general_exponent (by decide)

end Mandelbrot
end
