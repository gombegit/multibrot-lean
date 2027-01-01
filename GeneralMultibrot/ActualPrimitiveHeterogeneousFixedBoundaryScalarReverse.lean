/- Actual finite union graph: the canonical fixed-label scalar cannot
miss a true eligible physical branch approaching its base parameter. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalBoundaryIncomingZeros
public import GeneralMultibrot.ActualPrimitiveIncomingBranchFromHeterogeneousAtlasUnion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryIncomingZeros
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveWeakCopyCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveIncomingBranchFromHeterogeneousAtlasUnion
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale)
namespace GeneralMultibrot.ActualPrimitiveHeterogeneousFixedBoundaryScalarReverse
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_heterogeneous_fixed_boundary_scalar_reverse
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1){I:Type*}[Finite I]
    (A:I→RoomEntry)(σ a:ℂ)(L:ℝ)(hσ:σ^(d-1)=(d:ℂ)^n)
    (Copy:PrimitiveCopyMember (p:=n+1) hd a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {c₀ y:ℂ}(hy0:y≠0)(hy:y∈frontier (multibrotSet d))
    (R₂:MarkedReturnData d (n+1) c₀)
    {K₂ N₂:Set ℂ}(hScaled₂:(fun z:ℂ=>coeffScale d n σ c₀*z) ''littleFill R₂.L=K₂)
    (hN₂:IsOpen N₂)(hKN₂:K₂⊆N₂)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hMapH:H ''filledJuliaSet d y=K₂)
    (hConjH:∀z,H z∈N₂→normalizedReturn d (n+1) (coeffScale d n σ) c₀ (H z)=H (criticalIter d y z))
    (hAEH:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)
    (hKX:H ''filledJuliaSet d y⊆X)
    {q:ℂ→Tan d X}(hq:ContinuousAt q c₀)
    (hActual:∀ᶠ c in 𝓝 c₀,EqOn (fn (q c)) (normalizedReturn d (n+1) (coeffScale d n σ) c) X)
    (hBase:EqOn (fn (q c₀)) (conjugateIter d y H) X)
    (hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ))
    (S:CanonicalBoundaryChart d y H X (q c₀)):
    ∀ᶠ c in 𝓝 c₀,(c,y)∈roomAtlasGraph d n A σ a L Y→S.Ψ (tanRestrict S.sub (q c))=0:=by
  by_contra hn
  have hFreq:∃ᶠ c in 𝓝 c₀,(c,y)∈roomAtlasGraph d n A σ a L Y∧
      S.Ψ (tanRestrict S.sub (q c))≠0:=by
    simpa only[Filter.not_eventually,not_imp] using hn
  obtain ⟨c,hc,hBad⟩:=exists_seq_forall_of_frequently (hFreq.and_eventually hActual)
  obtain ⟨φ,hφ,⟨T⟩⟩:=actual_incoming_branch_from_heterogeneous_atlas_union hd hp A σ a L hσ
    Copy hY hYM hClass hy0 hc tendsto_const_nhds (fun j=>(hBad j).1.1)
    R₂ hScaled₂ hN₂ hKN₂ hH hH0 hMapH hConjH hAEH (fun j=>(hBad j).2)
  have hqφ:=hq.tendsto.comp (hc.comp hφ.tendsto_atTop)
  obtain ⟨ψ,hψ,hZero⟩:=actual_canonical_boundary_incoming_zeros hd hy hH hH0 hAEH
    hX hX0 hXb hKX hBase hJet S hqφ T
  have hFalse:∀ᶠ j in atTop,False:=hZero.mono fun j hj=>(hBad (φ (ψ j))).1.2 hj
  exact hFalse.exists.choose_spec
end GeneralMultibrot.ActualPrimitiveHeterogeneousFixedBoundaryScalarReverse
