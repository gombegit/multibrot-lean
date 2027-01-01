/- Incoming actual chart-graph samples may lie in DIFFERENT atlas
charts. Select a genuine fixed chart cofinally by finite pigeonhole,
retain its compact base Weak source, then derive the true corrected
incoming branch. The chosen base marked return/hybrid may be from
another chart; actual same-core uniqueness aligns it. -/
module
public import GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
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
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveIncomingBranchFromCopyEligibleSamples
open GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale)
namespace GeneralMultibrot.ActualPrimitiveIncomingBranchFromHeterogeneousAtlasUnion
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_incoming_branch_from_heterogeneous_atlas_union
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1){I:Type*}[Finite I]
    (S:I→RoomEntry)(σ a:ℂ)(L:ℝ)(hσ:σ^(d-1)=(d:ℂ)^n)
    (Copy:PrimitiveCopyMember (p:=n+1) hd a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {c₀ y:ℂ}(hy0:y≠0)
    {c labels:ℕ→ℂ}(hc:Tendsto c atTop (𝓝 c₀))(hy:Tendsto labels atTop (𝓝 y))
    (hΓ:∀j,(c j,labels j)∈roomAtlasGraph d n S σ a L Y)
    (R₂:MarkedReturnData d (n+1) c₀)
    {K₂ N₂:Set ℂ}(hScaled₂:(fun z:ℂ=>coeffScale d n σ c₀*z) ''littleFill R₂.L=K₂)
    (hN₂:IsOpen N₂)(hKN₂:K₂⊆N₂)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hMapH:H ''filledJuliaSet d y=K₂)
    (hConjH:∀z,H z∈N₂→normalizedReturn d (n+1) (coeffScale d n σ) c₀ (H z)=H (criticalIter d y z))
    (hAEH:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {V:Set ℂ}{q:ℕ→Tan d V}
    (hq:∀j,EqOn (fn (q j)) (normalizedReturn d (n+1) (coeffScale d n σ) (c j)) V):
    ∃φ:ℕ→ℕ,StrictMono φ∧Nonempty
      (IncomingBranch d hd y (labels∘φ) H V (q∘φ)):=by
  classical
  have hEvery(j:ℕ):∃i:I,(c j,labels j)∈roomGraph d n (S i) σ a L Y:=
    mem_iUnion.1 (hΓ j)
  have hFreq:∃ᶠ j in atTop,∃i∈(univ:Set I),(c j,labels j)∈roomGraph d n (S i) σ a L Y:=
    (Eventually.of_forall fun j=>by obtain ⟨i,hi⟩:=hEvery j;exact ⟨i,mem_univ _,hi⟩).frequently
  obtain ⟨i,_,hi⟩:=(Set.toFinite (univ:Set I)).frequently_exists.1 hFreq
  obtain ⟨τ,hτ,hτΓ⟩:=extraction_of_frequently_atTop hi
  have hCompact:IsCompact (ActualEligibleGraph (d:=d) (n:=n) (S i).X σ (S i).cap (S i).Up a Y):=
    actual_copy_eligible_graph_compact hd hp (S i).X σ hσ (S i).cap (S i).Up a Copy hY hYM hClass
  have hPair:Tendsto (fun j=>(c (τ j),labels (τ j))) atTop (𝓝 (c₀,y)):=
    (hc.comp hτ.tendsto_atTop).prodMk_nhds (hy.comp hτ.tendsto_atTop)
  have hBase:(c₀,y)∈ActualEligibleGraph (d:=d) (n:=n) (S i).X σ (S i).cap (S i).Up a Y:=
    hCompact.isClosed.mem_of_tendsto hPair (Eventually.of_forall fun j=>(hτΓ j).1)
  obtain ⟨_,_,W,_⟩:=hBase
  obtain ⟨ψ,hψ,hBranch⟩:=actual_incoming_branch_from_copy_eligible_samples hd hp
    (S i).X σ hσ (S i).cap (S i).Up a Copy hY hYM hClass hy0
    (hc.comp hτ.tendsto_atTop) (hy.comp hτ.tendsto_atTop)
    (fun j=>(hτΓ j).1) W R₂ hScaled₂ hN₂ hKN₂ hH hH0 hMapH hConjH hAEH
    (fun j=>hq (τ j))
  exact ⟨τ∘ψ,hτ.comp hψ,hBranch⟩
end GeneralMultibrot.ActualPrimitiveIncomingBranchFromHeterogeneousAtlasUnion
