/- Direct root census adapter. The parameter diameter proof needs only
a finite literal candidate fiber and an individual root-order bound.
There is no requirement to construct a label-continuous weighted census
on a corridor connecting the boundary to the central attracting model.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
public import GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
public import GeneralMultibrot.ActualPrimitiveElectedAtlasBothSequencePatch
public import GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
public import GeneralMultibrot.ActualPrimitiveAdjoinedBoundaryRoomAtlas
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped BigOperators
open GeneralMultibrot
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
namespace GeneralMultibrot.ActualPrimitiveElectedAtlasDirectCensusInputsM

theorem actual_elected_atlas_direct_census_inputs_m
    {d:ℕ}(hd:2≤d){S I J:Type*}(m:ℕ)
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
    (hFin:∀u,(Fiber (modelFirstGraph (roomAtlasGraph d (n u) R (σ u) (a u) (L u) Y) Y) y).Finite)
    (hCard:∀u,(Fiber (modelFirstGraph (roomAtlasGraph d (n u) R (σ u) (a u) (L u) Y) Y) y).ncard≤m)
    (hOrder:∀u i z,z∈physicalOO (n:=n u) (X i) (σ u) (a u) (L u)→
      (P u i).Ψ z=0→∃k:ℕ,analyticOrderAt (P u i).Ψ z=k∧k≤m):
    ∃Cand:S→Finset ℂ,
      (∀u z,z∈Cand u→z∈domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u))∧
      (∀u,(Cand u).card≤m)∧
      (∀u i z,z∈closure (physicalOO (n:=n u) (X i) (σ u) (a u) (L u))→
        (P u i).Ψ z=0→z∈Cand u)∧
      (∀u i z,z∈physicalOO (n:=n u) (X i) (σ u) (a u) (L u)→
        (P u i).Ψ z=0→∃k:ℕ,analyticOrderAt (P u i).Ψ z=k∧k≤m):=by
  classical
  let Cand(u:S):Finset ℂ:=(hFin u).toFinset
  have hCand(u:S):(Cand u:Set ℂ)=
      Fiber (modelFirstGraph (roomAtlasGraph d (n u) R (σ u) (a u) (L u) Y) Y) y:=
    (hFin u).coe_toFinset
  have hCard' (u:S):(Cand u).card≤m:=by
    rw[←Set.ncard_coe_finset,hCand u]
    exact hCard u
  have hU(u:S)(z:ℂ)(hz:z∈Cand u):
      z∈domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u):=by
    have hzG:z∈Fiber (modelFirstGraph (roomAtlasGraph d (n u) R (σ u) (a u) (L u) Y) Y) y:=by
      rw[←hCand u]
      exact hz
    change (z,y.val)∈roomAtlasGraph d (n u) R (σ u) (a u) (L u) Y at hzG
    obtain ⟨j,hj⟩:=mem_iUnion.1 hzG
    exact actual_roomOO_closure_component hd (hp u) (R j) (σ u) (a u) (hCap u j) (ha u) hj.2
  have hRoot:∀u i z,z∈closure (physicalOO (n:=n u) (X i) (σ u) (a u) (L u))→
      (P u i).Ψ z=0→z∈Cand u:=by
    intro u i z hz hZero
    have hG:=hGraph u i ((P u i).exactFiber z hz |>.mp hZero)
    rw[hX i] at hG
    change z∈(Cand u:Set ℂ)
    rw[hCand u]
    exact hG
  exact ⟨Cand,hU,hCard',hRoot,hOrder⟩

end GeneralMultibrot.ActualPrimitiveElectedAtlasDirectCensusInputsM
