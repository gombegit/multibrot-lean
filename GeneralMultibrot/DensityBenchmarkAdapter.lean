/- Exact benchmark/project definitional correspondence, independent of density. -/
module
public import GeneralMultibrot.DensityBenchmarkDefinitions
public import GeneralMultibrot.HyperbolicComponents
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Bornology
section
namespace Mandelbrot

/-- The exact benchmark's nonescape locus agrees with the project's
bounded critical-orbit locus. -/
theorem density_multibrotSet_eq_project (n : ℕ) :
    Mandelbrot.multibrotSet n = GeneralMultibrot.multibrotSet n :=
  (GeneralMultibrot.multibrotSet_eq_nonescape n).symm

/-- The benchmark's actual derivative definition agrees with the
positive-period multiplier condition, for every degree and parameter. -/
theorem density_attracting_locus_eq (n : ℕ) :
    {c : ℂ | ∃ m z, Mandelbrot.IsAttractingCycle (fun z ↦ z ^ n + c) m z} =
    GeneralMultibrot.hyperbolicLocus n := by
  ext c
  constructor
  · rintro ⟨m,z,hm,hPer,_,hMul⟩
    have h := GeneralMultibrot.deriv_iterate_eq_cycleMultiplier n c z m
    change ‖deriv (GeneralMultibrot.criticalIter n c)^[m] z‖ < 1 at hMul
    rw [h] at hMul
    exact ⟨m,z,⟨hm,hPer⟩,hMul⟩
  · rintro ⟨m,z,hPer,hMul⟩
    refine ⟨m,z,hPer.1,hPer.2,?_ ,?_⟩
    · exact (GeneralMultibrot.differentiable_iterate n c m) z
    · change ‖deriv (GeneralMultibrot.criticalIter n c)^[m] z‖ < 1
      rwa [GeneralMultibrot.deriv_iterate_eq_cycleMultiplier]

end Mandelbrot
end
