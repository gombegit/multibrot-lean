/- Convert a global actual heterogeneous fiber count into the exact
physical candidate Finset for the local jet localization. Every
candidate remains in the same normalized defining-center component,
and its individual canonical order is bounded by the full positive
weight sum, without multiplying by the number of charts. -/
module
public import GeneralMultibrot.ActualPrimitiveHeterogeneousBoundaryOnlyMovingCensus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped BigOperators
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
namespace GeneralMultibrot.ActualPrimitiveHeterogeneousCensusCandidates
set_option maxHeartbeats 3000000

theorem actual_heterogeneous_census_candidates
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1){I:Type*}(S:I→RoomEntry)
    (σ a:ℂ)(L:ℝ)(hCap:∀i,(S i).cap/2<L)
    (ha:‖(normalizedCriticalPolynomial d n σ).eval a‖<L)
    {Y:Set ℂ}(y:Y)(m:Y→ℂ→ℕ):
    let G:=modelFirstGraph (roomAtlasGraph d n S σ a L Y) Y
    (Fiber G y).Finite→(Fiber G y).ncard≤(d-1)^2→
      (∑ᶠ c∈Fiber G y,m y c)≤(d-1)^2→
    ∃C:Finset ℂ,(C:Set ℂ)=Fiber G y∧C.card≤(d-1)^2∧
      (∀c∈C,c∈domain (normalizedCriticalPolynomial d n σ) L a)∧
      ∀c∈C,m y c≤(d-1)^2:=by
  dsimp only
  intro hFin hCard hSum
  let G:=modelFirstGraph (roomAtlasGraph d n S σ a L Y) Y
  let C:=hFin.toFinset
  have hC:(C:Set ℂ)=Fiber G y:=hFin.coe_toFinset
  have hCard':C.card≤(d-1)^2:=by rw[←Set.ncard_coe_finset,hC];exact hCard
  refine ⟨C,hC,hCard',?_,?_⟩
  · intro c hc
    have hcG:c∈Fiber G y:=hC ▸ hc
    change (c,y.val)∈roomAtlasGraph d n S σ a L Y at hcG
    obtain ⟨i,hi⟩:=mem_iUnion.1 hcG
    exact actual_roomOO_closure_component hd hp (S i) σ a (hCap i) ha hi.2
  · intro c hc
    have hSum':∑ w∈C,m y w≤(d-1)^2:=by
      rwa[finsum_mem_eq_finite_toFinset_sum (m y) hFin] at hSum
    exact (Finset.single_le_sum (fun w hw=>Nat.zero_le (m y w)) hc).trans hSum'

end GeneralMultibrot.ActualPrimitiveHeterogeneousCensusCandidates
