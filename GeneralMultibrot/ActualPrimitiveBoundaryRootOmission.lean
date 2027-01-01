/- An exceptional single defining root can be omitted from the
boundary patch construction: the remaining ambient frontier
is dense for every nontrivial compact connected planar copy.
The statement uses actual continuum topology, not global tuning. -/
module
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Complex.Basic
public import GeneralMultibrot.ActualPrimitiveFiniteBoundaryExceptions
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPrimitiveBoundaryRootOmission
set_option maxHeartbeats 2000000

theorem actual_frontier_no_isolated_point {A:Set ℂ}(hA:IsCompact A)
    (hAc:IsPreconnected A)(hNon:A.Nontrivial){x:ℂ}(hx:x∈frontier A):
    x∈closure (frontier A\{x}) := by
  exact GeneralMultibrot.ActualPrimitiveFiniteBoundaryExceptions.actual_boundary_minus_finite_dense
    hA.isClosed hAc hNon (Set.finite_singleton x) hx

theorem actual_frontier_minus_root_dense {A:Set ℂ}(hA:IsCompact A)
    (hAc:IsPreconnected A)(hNon:A.Nontrivial)(x:ℂ):
    closure (frontier A\{x})=frontier A:=by
  apply subset_antisymm
  · exact isClosed_frontier.closure_subset_iff.2 diff_subset
  · intro z hz
    by_cases he:z=x
    · subst z;exact actual_frontier_no_isolated_point hA hAc hNon hz
    · exact subset_closure ⟨hz,he⟩

/-- Any closed cover verified on all nonroot boundary
points automatically covers the root. -/
theorem actual_closed_cover_of_nonroot_frontier {A C:Set ℂ}(hA:IsCompact A)
    (hAc:IsPreconnected A)(hNon:A.Nontrivial)(hC:IsClosed C){x:ℂ}
    (hCover:frontier A\{x}⊆C):frontier A⊆C:=by
  rw[←actual_frontier_minus_root_dense hA hAc hNon x]
  exact hC.closure_subset_iff.2 hCover
end GeneralMultibrot.ActualPrimitiveBoundaryRootOmission
