/- The complete selected finite boundary atlas local patch adapter.
Both hSelectSeq and hTransSeq are constructed using the same actual
Good charts, selected marked regular boundary frames, common recovered
frame and literal physical scalar packets. The only inputs from the
global heterogeneous weighted census are candidate membership and
STRICT root order. Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedBoundaryActualLocalPatch
public import GeneralMultibrot.ActualPrimitiveBoundaryFixedModelCorridor
public import GeneralMultibrot.ActualPrimitiveElectedAtlasCensusInputs
public import GeneralMultibrot.ActualPrimitiveRegularMarkedPhysicalFrameSamples
public import GeneralMultibrot.ActualPrimitiveSelectedPhysicalLabelSequence
public import GeneralMultibrot.ActualPrimitiveSelectedPhysicalFrontierSequence
public import GeneralMultibrot.ActualPrimitiveElectedPhysicalStrictPatchBudget
public import GeneralMultibrot.ActualPrimitiveCommonDegreeRobustPerturbationAtlas
public import GeneralMultibrot.ActualPrimitiveRegularCopyJetEligible
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial MeasureTheory
open scoped Classical
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
open GeneralMultibrot.ActualPrimitiveSelectedPhysicalLabelSequence
open GeneralMultibrot.ActualPrimitiveSelectedPhysicalFrontierSequence
open GeneralMultibrot.ActualPrimitiveElectedPhysicalStrictPatchBudget
open GeneralMultibrot.ActualPrimitiveCommonHybridPerturbationRoom
open GeneralMultibrot.ActualPrimitiveRegularCopyBoundaryLabel
open GeneralMultibrot.ActualPrimitiveRegularCopyJetEligible
open GeneralMultibrot.ActualPrimitiveCopyCorridorFitStrictEligible
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.ActualPrimitiveUniversalRegularPhysicalSamples
open GeneralMultibrot.ActualPrimitiveUniversalSampleCapElection
open GeneralMultibrot.ActualPrimitiveRegularPhysicalSampleDomain
open GeneralMultibrot.ActualPrimitiveElectedAtlasBothSequencePatch
open GeneralMultibrot.ActualPrimitiveElectedAtlasCensusInputs
open GeneralMultibrot.ActualPrimitiveRegularMarkedPhysicalFrameSamples
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveFiniteAtlasEligibleUnion
open GeneralMultibrot.ActualPrimitiveAdjoinedBoundaryRoomAtlas
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
open GeneralMultibrot.ActualPrimitiveCopySizeAfterVariableCapPatches
open GeneralMultibrot.ActualPrimitiveCenterRadius
open scoped BigOperators
open GeneralMultibrot.ActualPrimitiveBoundaryFixedModelCorridor
open GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveCommonDegreeRobustPerturbationAtlas
open GeneralMultibrot.ActualPrimitiveFixedBoundaryActualLocalPatch
open GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
namespace GeneralMultibrot.ActualPrimitiveCopySizeFromHeterogeneousCensus
set_option maxHeartbeats 10000000

def LiteralLocalCensus {d:ℕ}(hd:2≤d){y:ℂ}{Y:Set ℂ}(hyY:y∈Y)
    {floor Δ ξ:ℝ}(S:Finset RoomEntry)
    (A:Finset {X:JetChart d hd//X.a=y∧floor<X.cap∧Nonempty (RobustReverseBoundaryScalarDatum X.toCopyCorridorRoomChart Δ ξ)}):Prop:=
      let I:Type:={X // X∈A}
      let X:I→JetChart d hd:=fun i=>i.val.val
      let rooms:=adjoinedRooms S A Subtype.val
      let G (n:ℕ)(σ a:ℂ)(L:ℝ):=modelFirstGraph (roomAtlasGraph d n (fun j:↥rooms=>j.val) σ a L Y) Y
      let y':Y:=⟨y,hyY⟩
      ∀{n:ℕ}(hp:3≤n+1)(σ a:ℂ)(hs:σ^(d-1)=(d:ℂ)^n)(ha:IsCenter d a (n+1))
        (Copy:PrimitiveCopyMember (p:=n+1) hd a)
        (L:ℝ)(hCap:∀j:↥rooms,j.val.cap/2<L)
        (haL:‖(normalizedCriticalPolynomial d n σ).eval a‖<L)
        (hU:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a))
        (D:∀i,RobustReverseBoundaryScalarDatum (X i).toCopyCorridorRoomChart Δ ξ)
        (P:∀i,PhysicalScalarPacket (n:=n) (X i) (D i).datum σ a L Y),
        ∃m:Y→ℂ→ℕ,
          (Fiber (G n σ a L) y').Finite∧(Fiber (G n σ a L) y').ncard≤(d-1)^2∧
          (∑ᶠ c∈Fiber (G n σ a L) y',m y' c)≤(d-1)^2∧
          ∀i z,z∈physicalOO (n:=n) (X i) σ a L→(P i).Ψ z=0→
            analyticOrderAt (P i).Ψ z=m y' z

theorem actual_copy_size_from_heterogeneous_census {d:ℕ}(hd:2≤d)
    (hWeighted:∀{b B C ρ floor Δ ξ:ℝ}
      (hb:0<b)(hB:0<B)(hC:0≤C)(hρ:0≤ρ)(hρ1:ρ<1)
      (hΔ:1≤Δ)(hξ:0<ξ)(R:PerturbationRoom (d:=d) b B ρ Δ ξ)
      (hFactory:CopyLinkedFrameFactory hd b B C ρ)(hHybrid:CorridorHybridFactory d b B C ρ Δ ξ)
      {Y:Set ℂ}(hY:IsCompact Y)(hYc:IsPreconnected Y)(hY0:(0:ℂ)∈Y)
      (hYM:Y⊆multibrotSet d)
      (hClass:∀v∈Y,v∈frontier (multibrotSet d)∨∃u:ℂ,criticalIter d v u=u∧‖(d:ℂ)*u^(d-1)‖<1)
      {y:ℂ}(hy:y∈frontier (multibrotSet d))(hyY:y∈Y)
      (S:Finset RoomEntry)
      (A:Finset {X:JetChart d hd//X.a=y∧floor<X.cap∧Nonempty (RobustReverseBoundaryScalarDatum X.toCopyCorridorRoomChart Δ ξ)})
      (hCover:∀T:CorridorFrame d Y b B C ρ,∃X∈S,ModelRoomFits T.L X.X X.Up X.cap),
      LiteralLocalCensus hd hyY S A):
    ∃K>0,∀{n:ℕ}(hp:3≤n+1){c σ:ℂ}(H:HyperbolicMultiplierChart d (n+1) c)
      (hσ:σ^(d-1)=(d:ℂ)^n)(W:PrimitiveCopyMember (p:=n+1) hd H.center),
      Metric.diam (actualNarrowCopy hd W.E (n+1) W.A W.B W.r)≤K*‖deriv H.ψ 0‖:=by
  obtain ⟨b,B,C,ρ,floor,hb,hB,hC,hρ,hρ1,hfloor,Δ,ξ,hΔ,hξ,hFactory,hHybrid,hR,hGlobal,hMarked,hAtlas⟩:=
    actual_common_degree_robust_perturbation_atlas hd
  obtain ⟨R⟩:=hR
  obtain ⟨Y,hY,hYc,hY0,hBY,hYM,hClass₀⟩:=actual_boundary_fixed_model_corridor hd
  have hClass:∀v∈Y,v∈frontier (multibrotSet d)∨∃u:ℂ,criticalIter d v u=u∧‖(d:ℂ)*u^(d-1)‖<1:=by
    intro v hv
    rcases hClass₀ v hv with h|⟨u,hp,hm⟩
    · exact Or.inl h
    · have hfix:criticalIter d v u=u:=by simpa[orbitPoint] using hp.2
      exact Or.inr ⟨u,hfix,by rwa[cycleMultiplier_one] at hm⟩
  obtain ⟨S,hFloor,hCover⟩:=hGlobal hY hYM hClass
  apply actual_primitive_copy_size_after_variable_cap_patches hd
  intro y hy
  have hy0:y≠0:=by
    intro he
    have hInterior:(0:ℂ)∈interior (multibrotSet d):=
      mem_interior_iff_mem_nhds.2 (mem_of_superset (closedBall_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/4))
        (closedBall_quarter_subset_multibrotSet hd))
    exact Set.disjoint_left.1 disjoint_interior_frontier hInterior (he ▸ hy)
  obtain ⟨η,hη,A,hLocal,hRecover⟩:=hAtlas hY hYM hClass y hy0 hy
  have hCensus:LiteralLocalCensus hd (hBY hy) S A:=hWeighted hb hB hC.le hρ hρ1 hΔ hξ R hFactory hHybrid hY hYc hY0 hYM hClass
    hy (hBY hy) S A hCover
  exact actual_fixed_boundary_actual_local_patch hd hy hy0 hb hB hC.le hρ hρ1 hΔ hξ R
    hY hYM hBY hClass hHybrid hFactory hMarked hη S A hLocal hRecover hCensus

end GeneralMultibrot.ActualPrimitiveCopySizeFromHeterogeneousCensus
