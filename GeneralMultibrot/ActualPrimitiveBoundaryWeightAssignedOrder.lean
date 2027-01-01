/- Every genuine physical boundary weight has the canonical weight
chosen by the heterogeneous census, whether or not its own chart
was the strict representative originally used to choose a residual. -/
module
public import GeneralMultibrot.ActualPrimitiveHeterogeneousActualGoodWeights
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveHeterogeneousActualGoodWeights
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
open GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
namespace GeneralMultibrot.ActualPrimitiveBoundaryWeightAssignedOrder

theorem actual_boundary_weight_assigned_order
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1){σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)
    {Y:Set ℂ}{G:Set (Y × ℂ)}(m:Y→ℂ→ℕ)
    (hLocal:∀y z,z∈Fiber G y→∃A:FixedResidual G y z,ActualRoomGood d n σ y z A)
    (hOrd:∀y z,z∈Fiber G y→∀A:FixedResidual G y z,ActualRoomGood d n σ y z A→analyticOrderNatAt A.F z=m y z)
    {y:Y}{z:ℂ}(hz:z∈Fiber G y)(hy:y.val∈frontier (multibrotSet d))
    (W:BoundaryPhysicalWeight d n σ z y.val):W.weight=m y z:=by
  obtain ⟨A,hA⟩:=hLocal y z hz
  have hM:=hOrd y z hz A hA
  rcases hA with ⟨_,V,hV⟩| V0
  · exact (actual_boundary_physical_weight_unique hd hp hσ hy V W).trans (hV.trans hM)
  · let V:=Classical.choice V0
    have hInt:y.val∈interior (multibrotSet d):=
      attracting_mem_interior_multibrotSet hd ⟨1,V.ζ y.val,V.model.1,V.model.2.1 ▸ V.model.2.2⟩
    exact False.elim (Set.disjoint_left.1 disjoint_interior_frontier hInt hy)

end GeneralMultibrot.ActualPrimitiveBoundaryWeightAssignedOrder
