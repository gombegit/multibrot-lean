module
import GeneralMultibrot.DensityProof
import GeneralMultibrot.DensityBenchmarkBoundary

open Set Topology Filter Bornology Function

attribute [-instance] instCommCStarAlgebraComplex

-- Check the actual target independently of the proof's intermediate names.
#check Mandelbrot.density_of_hyperbolicity_general_exponent
#check Mandelbrot.density_of_hyperbolicity

example {n : ℕ} (hn : 2 ≤ n) :
    {c : ℂ | ¬ Tendsto (fun k ↦ (fun z ↦ z ^ n + c)^[k] 0) atTop (cobounded ℂ)}
      ⊆ closure {c : ℂ | ∃ m z, 0 < m ∧
        (fun w : ℂ ↦ w ^ n + c).IsPeriodicPt m z ∧
        DifferentiableAt ℂ ((fun w : ℂ ↦ w ^ n + c)^[m]) z ∧
        ‖deriv ((fun w : ℂ ↦ w ^ n + c)^[m]) z‖ < 1} :=
  Mandelbrot.density_of_hyperbolicity_general_exponent hn

#print axioms Mandelbrot.density_of_hyperbolicity_frontier_general_exponent
#print axioms Mandelbrot.multibrotSet
#print axioms Mandelbrot.IsAttractingCycle
#print axioms Mandelbrot.density_multibrotSet_eq_project
#print axioms Mandelbrot.density_attracting_locus_eq
#print axioms GeneralMultibrot.DensityBoundaryCenters.frontier_subset_closure_hyperbolic
#print axioms GeneralMultibrot.DensityHyperbolicComponents.hyperbolicComponent_eq_interiorComponent
#print axioms GeneralMultibrot.DensityContactCountable.nonrepellingClosure_contacts_countable
#print axioms GeneralMultibrot.DensityFiniteCutInterior.indistinguishable_of_open_preconnected_closure
#print axioms GeneralMultibrot.ActualGeneralMultibrotLocalConnectedDirect.actual_boundary_repelling_pair_rigidity
#print axioms GeneralMultibrot.interior_multibrotSet_subset_hyperbolicLocus
#print axioms GeneralMultibrot.interior_multibrotSet_eq_hyperbolicLocus
#print axioms GeneralMultibrot.multibrotSet_subset_closure_hyperbolicLocus
#print axioms Mandelbrot.density_of_hyperbolicity_general_exponent
#print axioms Mandelbrot.density_of_hyperbolicity
