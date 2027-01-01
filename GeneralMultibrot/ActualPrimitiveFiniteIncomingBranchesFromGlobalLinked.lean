/- Incoming actual chart-graph samples may lie in DIFFERENT atlas
charts. Select a genuine fixed chart cofinally by finite pigeonhole,
retain its compact base Weak source, then derive the true corrected
incoming branch. The chosen base marked return/hybrid may be from
another chart; actual same-core uniqueness aligns it. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
public import GeneralMultibrot.ActualPrimitiveIncomingBranchFromGlobalLinkedGraph
public import GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchExtraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveIncomingBranchFromGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchExtraction
open GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale)
namespace GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchesFromGlobalLinked
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_finite_incoming_branches_from_global_linked
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1){J:Type*}[Finite J]
    {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)(σ a:ℂ)(L:ℝ)(Up:Set ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)
    (hFrames:FixedCenterFrameProvider d n a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {c₀ y:ℂ}(hy0:y≠0)
    {c:J→ℕ→ℂ}{labels:ℕ→ℂ}(hc:∀i,Tendsto (c i) atTop (𝓝 c₀))(hy:Tendsto labels atTop (𝓝 y))
    (hΓ:∀i j,(c i j,labels j)∈GlobalLinkedGraph d (n+1) a Y)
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
    {V:Set ℂ}{q:J→ℕ→Tan d V}
    (hq:∀i j,EqOn (fn (q i j)) (normalizedReturn d (n+1) (coeffScale d n σ) (c i j)) V):
    ∃φ:ℕ→ℕ,StrictMono φ∧∀i:J,Nonempty
      (IncomingBranch d hd y (labels∘φ) H V (q i∘φ)):=by
  apply actual_finite_incoming_branch_extraction hd
  intro i τ hτ
  exact actual_incoming_branch_from_global_linked_graph hd hp X σ a L Up hσ hFrames hY hYM hClass
    hy0 ((hc i).comp hτ.tendsto_atTop) (hy.comp hτ.tendsto_atTop) (fun j=>hΓ i (τ j)) hBase hGerm
    R₂ hScaled₂ hN₂ hKN₂ hH hH0 hMapH hConjH hAEH (fun j=>hq i (τ j))
end GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchesFromGlobalLinked
