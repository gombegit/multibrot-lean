module

public import GeneralMultibrot.LowDegree

public section

open Filter

namespace GeneralMultibrot

/-- Local connectedness of the bounded critical-orbit loci in degrees at least two
is equivalent to the all-natural-exponent formulation using nonescape. This
equivalence isolates the two elementary degrees and does not assume a proof
of either side. -/
theorem localConnectivity_allDegrees_iff :
    (∀ d : ℕ, 2 ≤ d → LocallyConnectedSpace
      ({c : ℂ | Bornology.IsBounded
        (Set.range (fun n : ℕ => ((fun z : ℂ => z ^ d + c)^[n]) (0 : ℂ)))} : Set ℂ)) ↔
    (∀ n : ℕ, LocallyConnectedSpace
      ({c : ℂ | ¬ Tendsto (fun k : ℕ ↦ (fun z : ℂ ↦ z ^ n + c)^[k] 0)
        atTop (Bornology.cobounded ℂ)} : Set ℂ)) := by
  constructor
  · intro h n
    rw [← multibrotSet_eq_nonescape n]
    match n with
    | 0 => exact multibrot_zero_locallyConnected
    | 1 => exact multibrot_one_locallyConnected
    | k + 2 => exact h (k+2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))
  · intro h d _
    change LocallyConnectedSpace (multibrotSet d)
    rw [multibrotSet_eq_nonescape d]
    exact h d

end GeneralMultibrot
