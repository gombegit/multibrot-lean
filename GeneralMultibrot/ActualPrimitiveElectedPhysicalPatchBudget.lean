/- One exact elected physical boundary atlas, its actual scalar
packets and finite true weighted-census candidates. This connects
the two sequence conclusions to the measured disk localization.
The cap is a component of the original normalized polynomial
at each sample; both sequence proofs use these same packets.
Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
public import GeneralMultibrot.ActualPrimitivePhysicalJetPatchFromSequences
public import GeneralMultibrot.ActualPrimitiveClosedChartScalarZeroNeighborhood
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitivePhysicalJetPatchFromSequences
open GeneralMultibrot.ActualPrimitiveClosedChartScalarZeroNeighborhood
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualPrimitiveElectedPhysicalPatchBudget
set_option maxHeartbeats 5000000

theorem actual_elected_physical_patch_budget
    {d:ℕ}(hd:2≤d){I S:Type*}[Fintype I][DecidableEq I]
    (X:I→JetChart d hd){Δ ξ:ℝ}
    (D:∀i,RobustReverseBoundaryScalarDatum (X i).toCopyCorridorRoomChart Δ ξ)
    (n:S→ℕ)(hp:∀u,3≤n u+1)(σ a:S→ℂ)
    (Copy:∀u,PrimitiveCopyMember (p:=n u+1) hd (a u))
    (L:S→ℝ)(hCap:∀u i,(X i).cap/2<L u)
    (ha:∀u,‖(normalizedCriticalPolynomial d (n u) (σ u)).eval (a u)‖<L u)
    (Disk:∀u,DiskCoordinates (domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u)) (a u))
    (hU:∀u,IsOpen (domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u)))
    {Y:Set ℂ}(P:∀u i,PhysicalScalarPacket (n:=n u) (X i) (D i).datum (σ u) (a u) (L u) Y)
    (C:S→Finset ℂ)(m:ℕ)
    (hC:∀u z,z∈C u→z∈domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u))
    (hCm:∀u,(C u).card≤m)
    (hZero:∀u i z,z∈closure (physicalOO (n:=n u) (X i) (σ u) (a u) (L u))→
      (P u i).Ψ z=0→z∈C u∧∃k:ℕ,analyticOrderAt (P u i).Ψ z=k∧k≤m)
    (T:S→Type*)(label:∀u,T u→ℂ)(point:∀u,T u→ℂ)(y:ℂ)
    (hTransSeq:∀(u:ℕ→S)(i:ℕ→I)(z:ℕ→ℂ),
      (∀k,z k∈frontier (physicalOO (n:=n (u k)) (X (i k)) (σ (u k)) (a (u k)) (L (u k))))→
      Tendsto (fun k=>‖(P (u k) (i k)).Ψ (z k)‖) atTop (𝓝 0)→
      ∃κ:ℝ,0<κ∧∃s:ℕ→ℕ,Tendsto s atTop atTop∧
      ∀ᶠ k in atTop,∃j:I,z (s k)∈physicalOO (n:=n (u (s k))) (X j) (σ (u (s k))) (a (u (s k))) (L (u (s k)))∧
        jetError (X j) (actualReturn d (n (u (s k))) (σ (u (s k))) (z (s k)))≤1∧
        ∀ᶠ w in 𝓝 (z (s k)),‖(P (u (s k)) j).Ψ w‖≤κ*‖(P (u (s k)) (i (s k))).Ψ w‖)
    (hSelectSeq:∀(u:ℕ→S)(z:∀k,T (u k)),
      Tendsto (fun k=>label (u k) (z k)) atTop (𝓝 y)→
      ∃s:ℕ→ℕ,Tendsto s atTop atTop∧∀ε>0,∀ᶠ k in atTop,∃i:I,
        point (u (s k)) (z (s k))∈closure (physicalOO (n:=n (u (s k))) (X i) (σ (u (s k))) (a (u (s k))) (L (u (s k))))∧
        ‖(P (u (s k)) i).Ψ (point (u (s k)) (z (s k)))‖<ε):
    ∃V:Set ℂ,IsOpen V∧y∈V∧∀u,
      ∃C':Finset ℂ,C'.card≤m∧(∀z∈C',z∈domain (normalizedCriticalPolynomial d (n u) (σ u)) (L u) (a u))∧
      ∀z:T u,label u z∈V→∃v∈C',‖φ ((Disk u).ψ v) ((Disk u).ψ (point u z))‖≤1/2:=by
  let OO(u:S)(i:I):=physicalOO (n:=n u) (X i) (σ u) (a u) (L u)
  have hFresh(u:S)(i:I):∃V:Set ℂ,IsOpen V∧closure (OO u i)⊆V∧V⊆(P u i).W∧
      (∀z∈V,(scalePolynomial d (n u) (σ u)).eval z≠0)∧AnalyticOnNhd ℂ (P u i).Ψ V∧
      (∀z∈V,¬∀ᶠ w in 𝓝 z,(P u i).Ψ w=0)∧
      (∀z∈V,(P u i).Ψ z=0→z∈C u∧∃k:ℕ,analyticOrderAt (P u i).Ψ z=k∧k≤m):=by
    have hGeom:=actual_physicalOO_geometry hd (hp u) (X i) (σ u) (a u) (hCap u i) (ha u) (hU u)
    have hIso:=actual_closed_chart_finite_zeros_not_locally_identical hGeom.1 (P u i).Ψ (C u)
      (fun z hz hzero=>(hZero u i z hz hzero).1)
    exact actual_closed_chart_scalar_zero_neighborhood (P u i).openW (P u i).room
      (P u i).analytic (scalePolynomial d (n u) (σ u)).continuous.continuousOn
      (fun z hz=>(P u i).scale z ((P u i).room hz)) hIso (C u) m (hZero u i)
  choose V hVo hCl hVW hSc hAna hIso hOrd using hFresh
  exact actual_physical_jet_patch_from_cofinal_sequences hd X n hp σ a Copy L hCap ha Disk hU C m hC hCm
    V (fun u i=>(P u i).Ψ) hVo hCl
    (fun u i=>(hVW u i).trans (P u i).component) hSc hAna hIso hOrd T label point y hTransSeq hSelectSeq
end GeneralMultibrot.ActualPrimitiveElectedPhysicalPatchBudget
