/-
Triviality of full parameter fibers in every degree at least two.
The proof supplies the boundary rigidity lemma for rational ray pairs
and uses hyperbolic components to handle interior crosscuts.
-/
module
public import GeneralMultibrot.FullFiberSpecializedDispatch
public import GeneralMultibrot.FullFiberAssembly

@[expose] public section
noncomputable section
open Set
open GeneralMultibrot
open GeneralMultibrot.FullParameterFiber
open GeneralMultibrot.FullFiberAssembly

namespace GeneralMultibrot.FullFiberFinalCandidate

/-- All ordinary parameter fibers for d >= 2 are singleton, with real rational
separation lines including interior-component crosscuts. -/
theorem canonicalFullFiber_singleton {d : ℕ} (hd : 2 ≤ d)
    {c : ℂ} (hc : c ∈ multibrotSet d) :
    canonicalFullFiber d hd c = {c} := by
  apply canonicalFullFiber_singleton_of_boundary_rational_pair_rigidity hd _ hc
  intro a b ha hb haB hbB hPair
  exact GeneralMultibrot.FullFiberSpecialized.BoundaryRigidity.actual_boundary_repelling_pair_rigidity
    hd ha hb haB hbB hPair

end GeneralMultibrot.FullFiberFinalCandidate
