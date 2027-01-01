module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Dynamics.PeriodicPts.Defs

public section

/-!
# Density of hyperbolicity in the unicritical polynomial family

For each integer degree at least two, every neighborhood of any complex
parameter for which the orbit of zero does not escape contains a parameter
with an attracting periodic orbit. A positive return time suffices. The
derivative of that iterate at the periodic point must have modulus below one.
The second statement spells out the quadratic case for the Mandelbrot set.
The only hypothesis on the degree is its lower bound.
-/

open Set Topology Filter Bornology Function

/-- Density of attracting-cycle parameters in each Multibrot set of degree at least two. -/
theorem MultibrotDensity.density_of_hyperbolicity_general_exponent {d : ℕ} (hd : 2 ≤ d) :
    {c : ℂ | ¬ Tendsto (fun k ↦ (fun z ↦ z ^ d + c)^[k] 0) atTop (cobounded ℂ)}
      ⊆ closure {c : ℂ | ∃ m z, 0 < m ∧
        (fun w : ℂ ↦ w ^ d + c).IsPeriodicPt m z ∧
        DifferentiableAt ℂ ((fun w : ℂ ↦ w ^ d + c)^[m]) z ∧
        ‖deriv ((fun w : ℂ ↦ w ^ d + c)^[m]) z‖ < 1} := by
  sorry

/-- Density of attracting-cycle parameters in the Mandelbrot set. -/
theorem MultibrotDensity.density_of_hyperbolicity :
    {c : ℂ | ¬ Tendsto (fun k ↦ (fun z ↦ z ^ 2 + c)^[k] 0) atTop (cobounded ℂ)}
      ⊆ closure {c : ℂ | ∃ m z, 0 < m ∧
        (fun w : ℂ ↦ w ^ 2 + c).IsPeriodicPt m z ∧
        DifferentiableAt ℂ ((fun w : ℂ ↦ w ^ 2 + c)^[m]) z ∧
        ‖deriv ((fun w : ℂ ↦ w ^ 2 + c)^[m]) z‖ < 1} := by
  sorry
