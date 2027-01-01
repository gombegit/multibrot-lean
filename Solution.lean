module

public import GeneralMultibrot
public import GeneralMultibrot.AllDegrees

public section

-- The larger import graph also supplies a C*-algebra instance on ℂ.
-- Elaborate both statements using the normed field instance from the
-- minimal Challenge imports, so the kernel can read them in that environment.
section
attribute [-instance] instCommCStarAlgebraComplex

/-- The bounded-orbit definition unfolds directly to the set in the statement. -/
theorem GeneralMultibrot.all_multibrot_sets_locally_connected (d : ℕ) (hd : 2 ≤ d) :
    LocallyConnectedSpace
      ({c : ℂ | Bornology.IsBounded
        (Set.range (fun n : ℕ => ((fun z : ℂ => z ^ d + c)^[n]) (0 : ℂ)))} : Set ℂ) :=
  GeneralMultibrot.ActualGeneralMultibrotLocalConnectedDirect.multibrot_locallyConnected_of_two_le hd

/-- For every natural exponent, the critical orbit nonescape locus is locally connected. -/
theorem Mandelbrot.MLC_general_exponent (n : ℕ) :
    LocallyConnectedSpace
      ({c : ℂ | ¬ Filter.Tendsto (fun k : ℕ ↦ (fun z : ℂ ↦ z ^ n + c)^[k] 0)
        Filter.atTop (Bornology.cobounded ℂ)} : Set ℂ) :=
  GeneralMultibrot.localConnectivity_allDegrees_iff.mp
    GeneralMultibrot.all_multibrot_sets_locally_connected n

end
