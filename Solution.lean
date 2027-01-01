module

public import GeneralMultibrot.DensityProof

public section

-- Use the same complex normed field structure as the isolated Challenge.
attribute [-instance] instCommCStarAlgebraComplex

open Set Topology Filter Bornology Function

/-- Density of attracting-cycle parameters in each Multibrot set of degree at least two. -/
theorem MultibrotDensity.density_of_hyperbolicity_general_exponent {d : ℕ} (hd : 2 ≤ d) :
    {c : ℂ | ¬ Tendsto (fun k ↦ (fun z ↦ z ^ d + c)^[k] 0) atTop (cobounded ℂ)}
      ⊆ closure {c : ℂ | ∃ m z, 0 < m ∧
        (fun w : ℂ ↦ w ^ d + c).IsPeriodicPt m z ∧
        DifferentiableAt ℂ ((fun w : ℂ ↦ w ^ d + c)^[m]) z ∧
        ‖deriv ((fun w : ℂ ↦ w ^ d + c)^[m]) z‖ < 1} :=
  Mandelbrot.density_of_hyperbolicity_general_exponent hd

/-- Density of attracting-cycle parameters in the Mandelbrot set. -/
theorem MultibrotDensity.density_of_hyperbolicity :
    {c : ℂ | ¬ Tendsto (fun k ↦ (fun z ↦ z ^ 2 + c)^[k] 0) atTop (cobounded ℂ)}
      ⊆ closure {c : ℂ | ∃ m z, 0 < m ∧
        (fun w : ℂ ↦ w ^ 2 + c).IsPeriodicPt m z ∧
        DifferentiableAt ℂ ((fun w : ℂ ↦ w ^ 2 + c)^[m]) z ∧
        ‖deriv ((fun w : ℂ ↦ w ^ 2 + c)^[m]) z‖ < 1} :=
  Mandelbrot.density_of_hyperbolicity
