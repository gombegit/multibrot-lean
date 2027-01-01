/-
Density of hyperbolicity: consequence of the exact boundary rigidity
established by the original final dispatcher, with independent treatment
of the entire interiors. This extension adds no new mathematical axioms.
-/
module

public import GeneralMultibrot.DensityBoundaryCenters
public import GeneralMultibrot.DensityHyperbolicComponents
public import GeneralMultibrot.DensityContactCountable
public import GeneralMultibrot.DensityFiniteCutInterior

@[expose] public section
noncomputable section

open Set Filter Topology Metric Function Bornology
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualParameterCensus
open GeneralMultibrot.PrimitiveRegulatedCore
open GeneralMultibrot.DensityContactCountable
open GeneralMultibrot.DensityFiniteCutInterior
open GeneralMultibrot.DensityBoundaryCenters

namespace GeneralMultibrot

/-- A parameter with no attracting cycle cannot belong to the interior.
Two distinct boundary points of its putative interior component are
necessarily indistinguishable by all finite physical cuts. The countable
contact theorem lets both be chosen in the genuine repelling infinite-orbit
class, so the original boundary-rigidity proof rules out that component. -/
theorem interior_multibrotSet_subset_hyperbolicLocus_of_boundary_rigidity
    {d : ℕ} (hd : 2 ≤ d)
    (hLC : LocallyConnectedSpace (multibrotSet d))
    (hSep : ∀ a b : ℂ, a ∈ RepellingInfinite d → b ∈ RepellingInfinite d →
      a ∈ frontier (multibrotSet d) → b ∈ frontier (multibrotSet d) →
      ActualRepellingPairFiniteCutReduction.Indistinguishable d a b → a = b) :
    interior (multibrotSet d) ⊆ hyperbolicLocus d := by
  intro u hu
  by_contra hNo
  let U := connectedComponentIn (interior (multibrotSet d)) u
  have hUo : IsOpen U := isOpen_interior.connectedComponentIn
  have hUp : IsPreconnected U := isPreconnected_connectedComponentIn
  have huU : u ∈ U := mem_connectedComponentIn hu
  have hUM : U ⊆ multibrotSet d := (connectedComponentIn_subset _ _).trans interior_subset
  have hUb : Bornology.IsBounded U :=
    (isCompact_multibrotSet_of_two_le hd).isBounded.subset hUM
  have hComp : ∀ a ∈ hyperbolicLocus d,
      Comp (multibrotSet d) (connectedComponentIn (hyperbolicLocus d) a) := by
    intro a ha
    exact ⟨a, attracting_mem_interior_multibrotSet hd ha,
      DensityHyperbolicComponents.hyperbolicComponent_eq_interiorComponent hd ha⟩
  let N : Set ℂ := {x | x ∈ closure U ∧
    ∃ p z, PeriodicPointOfPeriod d x z p ∧ ‖cycleMultiplier d x z p‖ ≤ 1}
  have hN : N.Countable := nonrepellingClosure_contacts_countable hd hLC hu hNo hComp
  let E := algebraicExceptional d ∪ N
  have hE : E.Countable := (algebraicExceptional_countable hd).union hN
  obtain ⟨a, ha, b, hb, hab⟩ := nontrivial_sdiff_of_not_countable
    (frontier_not_countable_of_open_bounded hUo ⟨u,huU⟩ hUb) hE
  have hFront : frontier U ⊆ frontier (multibrotSet d) :=
    frontier_interior_component_subset u
  have hRep : ∀ x ∈ frontier U \ E, x ∈ RepellingInfinite d := by
    intro x hx
    have hxM : x ∈ multibrotSet d := (isClosed_multibrotSet d).frontier_subset (hFront hx.1)
    refine ⟨hxM, ?_, ?_⟩
    · intro z p hPer
      by_contra! hμ
      exact hx.2 (Or.inr (show x ∈ N from ⟨frontier_subset_closure hx.1, p, z, hPer, hμ⟩))
    · by_contra hRep
      exact hx.2 (Or.inl (Or.inr hRep))
  have hCut := indistinguishable_of_open_preconnected_closure hUo hUp hUM
    (frontier_subset_closure ha.1) (frontier_subset_closure hb.1)
  exact hab (hSep a b (hRep a ha) (hRep b hb) (hFront ha.1) (hFront hb.1) hCut)

end GeneralMultibrot
