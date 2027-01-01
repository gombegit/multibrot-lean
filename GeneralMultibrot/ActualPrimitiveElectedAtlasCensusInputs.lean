/- Exact finite candidate inputs for the elected local chart patch.
A single heterogeneous graph contains the elected atlas. The finite
candidate fiber and its weight bound are taken from that same graph. -/
module
public import GeneralMultibrot.ActualPrimitiveElectedAtlasBothSequencePatch
public import GeneralMultibrot.ActualPrimitiveHeterogeneousCensusCandidates
public import GeneralMultibrot.ActualPrimitiveAdjoinedBoundaryRoomAtlas
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped BigOperators
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveHeterogeneousCensusCandidates
open GeneralMultibrot.ActualPrimitiveAdjoinedBoundaryRoomAtlas
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveFiniteAtlasEligibleUnion
namespace GeneralMultibrot.ActualPrimitiveElectedAtlasCensusInputs

theorem actual_elected_atlas_census_inputs
    {d:ℕ}(hd:2≤d){S I J:Type*}
    (X:I→JetChart d hd){Δ ξ:ℝ}
    (D:∀i,RobustReverseBoundaryScalarDatum (X i).toCopyCorridorRoomChart Δ ξ)
    (R:J→RoomEntry)
    {Y:Set ℂ}(y:Y)(hX:∀i,(X i).a=y.val)
    (n:S→ℕ)(hp:∀u,3≤n u+1)(σ a:S→ℂ)(L:S→ℝ)
    (hCap:∀u j,(R j).cap/2<L u)
    (ha:∀u,‖(normalizedCriticalPolynomial d (n u) (σ u)).eval (a u)‖<L u)
    (P:∀u i,PhysicalScalarPacket (n:=n u) (X i) (D i).datum (σ u) (a u) (L u) Y)
    (hGraph:∀u i,chartGraph (n:=n u) (X i) (σ u) (a u) (L u) Y⊆
      roomAtlasGraph d (n u) R (σ u) (a u) (L u) Y)
    (m:S→Y→ℂ→ℕ)
    (hFin:∀u,(Fiber (modelFirstGraph (roomAtlasGraph d (n u) R (σ u) (a u) (L u) Y) Y) y).Finite)
    (hCard:∀u,(Fiber (modelFirstGraph (roomAtlasGraph d (n u) R (σ u) (a u) (L u) Y) Y) y).ncard≤(d-1)^2)
    (hSum:∀u,(∑ᶠ c∈Fiber (modelFirstGraph (roomAtlasGraph d (n u) R (σ u) (a u) (L u) Y) Y) y,m u y c)≤(d-1)^2)
    (hWeight:∀u i z,z∈physicalOO (n:=n u) (X i) (σ u) (a u) (L u)→
      (P u i).Ψ z=0→analyticOrderAt (P u i).Ψ z=m u y z):
    ∃Cand:S→Finset ℂ,
      (∀u z,z∈Cand u→z∈domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u))∧
      (∀u,(Cand u).card≤(d-1)^2)∧
      (∀u i z,z∈closure (physicalOO (n:=n u) (X i) (σ u) (a u) (L u))→
        (P u i).Ψ z=0→z∈Cand u)∧
      (∀u i z,z∈physicalOO (n:=n u) (X i) (σ u) (a u) (L u)→
        (P u i).Ψ z=0→∃k:ℕ,analyticOrderAt (P u i).Ψ z=k∧k≤(d-1)^2):=by
  classical
  choose Cand hCand hCard' hU hM using fun u=>
    actual_heterogeneous_census_candidates hd (hp u) R (σ u) (a u) (L u) (hCap u) (ha u)
      y (m u) (hFin u) (hCard u) (hSum u)
  have hRoot:∀u i z,z∈closure (physicalOO (n:=n u) (X i) (σ u) (a u) (L u))→
      (P u i).Ψ z=0→z∈Cand u:=by
    intro u i z hz hZero
    have hG:=hGraph u i ((P u i).exactFiber z hz |>.mp hZero)
    rw[hX i] at hG
    change z∈(Cand u:Set ℂ)
    rw[hCand u]
    exact hG
  refine ⟨Cand,hU,hCard',hRoot,?_⟩
  intro u i z hz hZero
  exact ⟨m u y z,hWeight u i z hz hZero,hM u z (hRoot u i z (subset_closure hz) hZero)⟩

end GeneralMultibrot.ActualPrimitiveElectedAtlasCensusInputs
