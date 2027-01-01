module
import GeneralMultibrot.FullFiberFinalCandidate

open GeneralMultibrot GeneralMultibrot.FullParameterFiber
open GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.FullFiberFinalCandidate

#check canonicalFullFiber_singleton

example (d : ℕ) (hd : 2 ≤ d) (c b : ℂ)
    (hc : c ∈ multibrotSet d) (hb : b ∈ multibrotSet d) (hne : b ≠ c) :
    Separated (canonicalExteriorData d hd) c b := by
  by_contra h
  have hmem : b ∈ canonicalFullFiber d hd c := ⟨hb, h⟩
  rw [canonicalFullFiber_singleton hd hc] at hmem
  exact hne (Set.mem_singleton_iff.mp hmem)

#print axioms GeneralMultibrot.FullParameterFiber.canonicalFullFiber
#print axioms GeneralMultibrot.FullFiberAssembly.canonicalFullFiber_singleton_of_boundary_rational_pair_rigidity
#print axioms GeneralMultibrot.FullFiberSpecialized.BoundaryRigidity.actual_boundary_repelling_pair_rigidity
#print axioms GeneralMultibrot.FullFiberFinalCandidate.canonicalFullFiber_singleton
