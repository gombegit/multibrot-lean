/- Incoming actual chart-graph samples may lie in DIFFERENT atlas
charts. Select a genuine fixed chart cofinally by finite pigeonhole,
retain its compact base Weak source, then derive the true corrected
incoming branch. The chosen base marked return/hybrid may be from
another chart; actual same-core uniqueness aligns it. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedLocalChart
public import GeneralMultibrot.ActualPrimitiveIncomingBranchFromLinkedEligibleSamples
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveGlobalLinkedLocalChart
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveIncomingBranchFromLinkedEligibleSamples
open GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale)
namespace GeneralMultibrot.ActualPrimitiveIncomingBranchFromGlobalLinkedGraph
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_incoming_branch_from_global_linked_graph
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)(σ a:ℂ)(L:ℝ)(Up:Set ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)
    (hFrames:FixedCenterFrameProvider d n a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {c₀ y:ℂ}(hy0:y≠0)
    {c labels:ℕ→ℂ}(hc:Tendsto c atTop (𝓝 c₀))(hy:Tendsto labels atTop (𝓝 y))
    (hΓ:∀j,(c j,labels j)∈GlobalLinkedGraph d (n+1) a Y)
    (hBase:(c₀,y)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y)
    (hGerm:∀ᶠ q in 𝓝 (c₀,y),q∈GlobalLinkedGraph d (n+1) a Y↔
      q∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y)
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
  have hPair:Tendsto (fun j=>(c j,labels j)) atTop (𝓝 (c₀,y)):=hc.prodMk_nhds hy
  have hLocal:∀ᶠ j in atTop,(c j,labels j)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y:=
    (hPair.eventually hGerm).mono (fun j h=>h.1 (hΓ j))
  obtain ⟨τ,hτ,hτΓ⟩:=extraction_of_frequently_atTop hLocal.frequently
  obtain ⟨_,_,W,_⟩:=hBase
  obtain ⟨ψ,hψ,hBranch⟩:=actual_incoming_branch_from_linked_eligible_samples hd hp
    X σ hσ L Up a hFrames hY hYM hClass hy0
    (hc.comp hτ.tendsto_atTop) (hy.comp hτ.tendsto_atTop)
    hτΓ W R₂ hScaled₂ hN₂ hKN₂ hH hH0 hMapH hConjH hAEH
    (fun j=>hq (τ j))
  exact ⟨τ∘ψ,hτ.comp hψ,hBranch⟩

end GeneralMultibrot.ActualPrimitiveIncomingBranchFromGlobalLinkedGraph
