module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.Connected.LocallyConnected

public section

/-!
# Local connectivity of the Multibrot parameter sets in all degrees

Fix a natural number `d ≥ 2`. For each complex parameter `c`, start at zero
and iterate the polynomial `z ↦ z ^ d + c`. The parameter set consists of
exactly those `c` for which this orbit is bounded. The bound may depend on
`c`. Local connectivity concerns the subspace topology from the complex
plane. It says that each parameter in this set has a neighbourhood basis
of connected sets relative to the parameter set.

At degree two the parameter set is the Mandelbrot set. The statement
includes all higher degrees and makes no assumptions about the itinerary
of the orbit or the parameter.

The second statement uses nonescape to infinity and covers every natural
exponent. For exponent zero the parameter set is the entire complex plane,
since the orbit is constant after the first step. For exponent one the orbit
has values k times c, so only c = 0 belongs to the set. For degrees at least
two, boundedness and nonescape define the same set.
-/

/-- For every degree at least two, the bounded critical-orbit locus is locally connected. -/
theorem GeneralMultibrot.all_multibrot_sets_locally_connected (d : ℕ) (hd : 2 ≤ d) :
    LocallyConnectedSpace
      ({c : ℂ | Bornology.IsBounded
        (Set.range (fun n : ℕ => ((fun z : ℂ => z ^ d + c)^[n]) (0 : ℂ)))} : Set ℂ) := by
  sorry

/-- For every natural exponent, the critical orbit nonescape locus is locally connected. -/
theorem Mandelbrot.MLC_general_exponent (n : ℕ) :
    LocallyConnectedSpace
      ({c : ℂ | ¬ Filter.Tendsto (fun k : ℕ ↦ (fun z : ℂ ↦ z ^ n + c)^[k] 0)
        Filter.atTop (Bornology.cobounded ℂ)} : Set ℂ) := by
  sorry
