/-
Definitions reproduced from FormalConjectures/Wikipedia/Mandelbrot.lean,
https://github.com/google-deepmind/formal-conjectures/tree/main/FormalConjectures/Wikipedia/Mandelbrot.lean
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0: https://www.apache.org/licenses/LICENSE-2.0
Only the two relevant definitions and the degree-two abbreviation are included.
No research-open declarations or assumptions are imported.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Dynamics.PeriodicPts.Defs

@[expose] public section

open Topology Set Function Filter Bornology Metric

namespace Mandelbrot

def multibrotSet (n : ℕ) : Set ℂ :=
  {c | ¬ Tendsto (fun k ↦ (fun z ↦ z ^ n + c)^[k] 0) atTop (cobounded ℂ)}

abbrev mandelbrotSet := multibrotSet 2

def IsAttractingCycle (f : ℂ → ℂ) (n : ℕ) (z : ℂ) : Prop :=
  (0 < n) ∧ f.IsPeriodicPt n z ∧ DifferentiableAt ℂ f^[n] z ∧ ‖deriv f^[n] z‖ < 1

end Mandelbrot
