/- One exact elected physical boundary atlas, its actual scalar
packets and finite true weighted-census candidates. This connects
the two sequence conclusions to the measured disk localization.
The cap is a component of the original normalized polynomial
at each sample; both sequence proofs use these same packets.
Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveElectedPhysicalPatchBudget
public import GeneralMultibrot.ActualPrimitiveFrontierRootOrderFromStrict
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
open GeneralMultibrot.ActualPrimitiveElectedPhysicalPatchBudget
open GeneralMultibrot.ActualPrimitiveFrontierRootOrderFromStrict
open GeneralMultibrot.ActualPrimitiveClosedChartScalarZeroNeighborhood
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualPrimitiveElectedPhysicalStrictPatchBudget
set_option maxHeartbeats 5000000

theorem actual_elected_physical_strict_patch_budget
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
    (hCand:∀u i z,z∈closure (physicalOO (n:=n u) (X i) (σ u) (a u) (L u))→
      (P u i).Ψ z=0→z∈C u)
    (hStrict:∀u i z,z∈physicalOO (n:=n u) (X i) (σ u) (a u) (L u)→
      (P u i).Ψ z=0→∃k:ℕ,analyticOrderAt (P u i).Ψ z=k∧k≤m)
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
  have hZero:=actual_closed_root_order_from_strict_root_order hd X D n hp σ a L hCap ha hU
    P C m hCand hStrict hTransSeq
  exact actual_elected_physical_patch_budget hd X D n hp σ a Copy L hCap ha Disk hU P C m
    hC hCm hZero T label point y hTransSeq hSelectSeq
end GeneralMultibrot.ActualPrimitiveElectedPhysicalStrictPatchBudget
