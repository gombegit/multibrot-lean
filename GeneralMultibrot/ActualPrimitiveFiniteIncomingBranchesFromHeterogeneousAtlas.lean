/- Incoming actual chart-graph samples may lie in DIFFERENT atlas
charts. Select a genuine fixed chart cofinally by finite pigeonhole,
retain its compact base Weak source, then derive the true corrected
incoming branch. The chosen base marked return/hybrid may be from
another chart; actual same-core uniqueness aligns it. -/
module
public import GeneralMultibrot.ActualPrimitiveIncomingBranchFromHeterogeneousAtlasUnion
public import GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchExtraction
public import GeneralMultibrot.ActualPrimitiveIncomingBranchFromCopyEligibleSamples
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveWeakCopyCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveIncomingBranchFromHeterogeneousAtlasUnion
open GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchExtraction
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveIncomingBranchFromCopyEligibleSamples
open GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale)
namespace GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchesFromHeterogeneousAtlas
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_finite_incoming_branches_from_heterogeneous_atlas
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1){I J:Type*}[Finite I][Finite J]
    (S:I→RoomEntry)(σ a:ℂ)(L:ℝ)(hσ:σ^(d-1)=(d:ℂ)^n)
    (Copy:PrimitiveCopyMember (p:=n+1) hd a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {c₀ y:ℂ}(hy0:y≠0)
    {c:J→ℕ→ℂ}{labels:ℕ→ℂ}(hc:∀i,Tendsto (c i) atTop (𝓝 c₀))(hy:Tendsto labels atTop (𝓝 y))
    (hΓ:∀i j,(c i j,labels j)∈roomAtlasGraph d n S σ a L Y)
    (R₂:MarkedReturnData d (n+1) c₀)
    {K₂ N₂:Set ℂ}(hScaled₂:(fun z:ℂ=>coeffScale d n σ c₀*z) ''littleFill R₂.L=K₂)
    (hN₂:IsOpen N₂)(hKN₂:K₂⊆N₂)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hMapH:H ''filledJuliaSet d y=K₂)
    (hConjH:∀z,H z∈N₂→normalizedReturn d (n+1) (coeffScale d n σ) c₀ (H z)=H (criticalIter d y z))
    (hAEH:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {V:Set ℂ}{q:J→ℕ→Tan d V}
    (hq:∀i j,EqOn (fn (q i j)) (normalizedReturn d (n+1) (coeffScale d n σ) (c i j)) V):
    ∃φ:ℕ→ℕ,StrictMono φ∧∀i:J,Nonempty
      (IncomingBranch d hd y (labels∘φ) H V (q i∘φ)):=by
  apply actual_finite_incoming_branch_extraction hd
  intro i τ hτ
  exact actual_incoming_branch_from_heterogeneous_atlas_union hd hp S σ a L hσ Copy hY hYM hClass
    hy0 ((hc i).comp hτ.tendsto_atTop) (hy.comp hτ.tendsto_atTop) (fun j=>hΓ i (τ j))
    R₂ hScaled₂ hN₂ hKN₂ hH hH0 hMapH hConjH hAEH (fun j=>hq i (τ j))
end GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchesFromHeterogeneousAtlas
