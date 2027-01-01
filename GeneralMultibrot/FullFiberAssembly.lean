/-
This step reduces the singleton-fiber statement to boundary rigidity
for rational ray pairs. FullFiberFinalCandidate supplies that lemma and
discharges the only remaining hypothesis of the reduction.
-/
module
public import GeneralMultibrot.FullFiberHyperbolicCrosscuts
public import GeneralMultibrot.FullFiberCanonicalPair
public import GeneralMultibrot.DensityProof

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.FullParameterFiber
open GeneralMultibrot.FullFiberFiniteGraph
open GeneralMultibrot.FullFiberCanonicalPair
open GeneralMultibrot.FullFiberClosureReduction
open GeneralMultibrot.FullFiberHyperbolicCrosscuts

namespace GeneralMultibrot.FullFiberAssembly

/-- The precise remaining mathematical input, now actual canonical
rational pair equivalence rather than arbitrary finite physical-cut
equivalence. It is not introduced as an axiom or a hidden assumption. -/
def BoundaryRationalPairRigidity (d : ℕ) : Prop :=
  ∀ a b : ℂ,a∈RepellingInfinite d → b∈RepellingInfinite d →
    a∈frontier (multibrotSet d) → b∈frontier (multibrotSet d) →
    CanonicalPairEquivalent d a b → a=b

theorem repellingInfinite_in_frontier {d : ℕ} (hd : 2≤d)
    {c : ℂ} (hc : c∈RepellingInfinite d) : c∈frontier (multibrotSet d) := by
  rw [(isClosed_multibrotSet d).frontier_eq]
  refine ⟨hc.1,?_⟩
  intro h
  rw [interior_multibrotSet_eq_hyperbolicLocus hd] at h
  obtain ⟨p,z,hP,hμ⟩ := h
  exact (not_lt_of_ge hμ.le) (hc.2.1 z p hP)

theorem canonicalFullFiber_singleton_of_boundary_rational_pair_rigidity {d : ℕ}
    (hd : 2≤d) (hBoundary : BoundaryRationalPairRigidity d)
    {c : ℂ} (hc : c∈multibrotSet d) : canonicalFullFiber d hd c={c} := by
  let E := canonicalExteriorData d hd
  have hE := canonicalExteriorData_eq d hd
  have hPair : RationalPairRigidity E := by
    intro a b ha hb h
    exact hBoundary a b ha hb (repellingInfinite_in_frontier hd ha)
      (repellingInfinite_in_frontier hd hb)
      (canonicalPairEquivalent_of_pair hd E hE h)
  exact ordinary_fullFiber_singleton_of_actual_pair_and_component_rigidity
    hd E hE hPair (actual_closed_hyperbolic_separation hd E hE) hc

end GeneralMultibrot.FullFiberAssembly
