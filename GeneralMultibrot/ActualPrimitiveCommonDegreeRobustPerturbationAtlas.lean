/- One degree-only choice of quantitative limits and cap floor precedes
both original linked/marked frames and every recovered weak frame.
The finite atlas is fixed at each nonzero corridor class independently
of physical sample parameters, renormalization periods, and Copy labels. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonHybridPerturbationRoom
public import GeneralMultibrot.ActualPrimitiveFullCorridorRoomAtlas
public import GeneralMultibrot.ActualPrimitiveCommonDegreeCopyCorridorJetAtlasCommonFrame
public import GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
public import GeneralMultibrot.ActualPrimitiveUniformCorridorHybridRoom
public import GeneralMultibrot.ActualPrimitiveUniversalCopyCorridorJetAtlas
public import GeneralMultibrot.ActualPrimitiveCopyCorridorJetAtlasWeakLimitCommonFrame
public import GeneralMultibrot.ActualPrimitiveOriginalCopyLinkedCorridorFrameProvider
public import GeneralMultibrot.ActualPrimitiveOriginalCopyCanonicalCorridorFrameProvider
public import GeneralMultibrot.ActualPrimitiveCopyCorridorAtlasPhysicalTransfer
public import GeneralMultibrot.ActualPrimitiveWeakLimitCopyDegreeOnlyRecovery
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakLimitCopyDegreeOnlyRecovery
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCommonCopyCorridorFrameAtlas GeneralMultibrot.ActualPrimitiveRecoveredFrameBoundsInherited
open GeneralMultibrot.ActualPrimitiveDegreeOnlyRecoveredFrameLimit GeneralMultibrot.ActualPrimitiveCopyCorridorAtlasPhysicalTransfer
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveUniversalCopyCorridorJetAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetAtlasWeakLimitCommonFrame
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveOriginalCopyLinkedCorridorFrameProvider
open GeneralMultibrot.ActualPrimitiveOriginalCopyCanonicalCorridorFrameProvider
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPrimitiveUniversalCopyCorridorJetAtlasOperatingRadius
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetRadiusShrink
open GeneralMultibrot.ActualPrimitiveCommonDegreeCopyCorridorJetAtlasCommonFrame
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
open GeneralMultibrot.ActualPrimitiveUniformCorridorHybridRoom
open GeneralMultibrot.ActualPrimitiveCommonHybridPerturbationRoom
open GeneralMultibrot.ActualPrimitiveFullCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveHeterogeneousRoomAtlasGraph
open GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
namespace GeneralMultibrot.ActualPrimitiveCommonDegreeRobustPerturbationAtlas
set_option maxHeartbeats 5000000

theorem actual_common_degree_robust_perturbation_atlas {d:ℕ}(hd:2≤d):
    ∃ b B C' ρ' floor:ℝ,0<b∧0<B∧0<C'∧0≤ρ'∧ρ'<1∧0<floor∧
    ∃Δ ξ:ℝ,1≤Δ∧0<ξ∧CopyLinkedFrameFactory hd b B C' ρ'∧
    CorridorHybridFactory d b B C' ρ' Δ ξ∧
    Nonempty (PerturbationRoom (d:=d) b B ρ' Δ ξ)∧
    (∀{Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
      (hClass:∀u∈Y,u∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d u b=b∧‖(d:ℂ)*b^(d-1)‖<1),
      ∃S:Finset RoomEntry,(∀X∈S,floor<X.cap)∧
        ∀T:CorridorFrame d Y b B C' ρ',∃X∈S,ModelRoomFits T.L X.X X.Up X.cap)∧
    (∀{Ymodel:Set ℂ}{n:ℕ}(hp:2≤n+1){c a σ y:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)(hc:c∈multibrotSet d)
      (R:MarkedReturnData d (n+1) c)
      (hSep:∀i<n+1,∀j<n+1,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L))
      (hLink:∀U:Set ℂ,IsOpen U→littleFill R.L⊆U→Linked d (n+1) c U a)
      (Copy:PrimitiveCopyMember (p:=n+1) hd a)
      (hy:y∈criticalIter d c ''littleFill R.L)(hRep:1<‖cycleMultiplier d c y (n+1)‖)
      {A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^(n+1))=phaseAngle A)
      (M:GlobalMarkedModel (y:=y) hd R A)(hM:M.a∈Ymodel),
      ∃T:CorridorFrame d Ymodel b B C' ρ',∃R':MarkedReturnData d (n+1) c,
        let α:=(scalePolynomial d n σ).eval c
        α≠0∧T.P=actualReturn d n σ c∧T.a=M.a∧
        T.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧T.L.V=(fun z:ℂ=>α*z) ''R'.L.V∧
        fill T.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧littleFill R'.L=littleFill R.L∧
        R'.L.V⊆ball (0:ℂ) 8∧
        (∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R'.L.U) R'.L.V)∧
        (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n+1) c U a))∧
    (∀{Ymodel:Set ℂ}(hY:IsCompact Ymodel)(hYM:Ymodel⊆multibrotSet d)
      (hClass:∀u∈Ymodel,u∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d u b=b∧‖(d:ℂ)*b^(d-1)‖<1)
      (y:ℂ)(hy0:y≠0)(hyB:y∈frontier (multibrotSet d)),
      ∃ε>0,∃T:Finset {X:JetChart d hd//X.a=y∧floor<X.cap∧Nonempty (RobustReverseBoundaryScalarDatum X.toCopyCorridorRoomChart Δ ξ)},
        (∀j:CorridorFrame d Ymodel b B C' ρ',dist j.a y<ε→∃X∈T,JetCorridorFits j.L X.val)∧
        (∀ (hy:y∈Ymodel) {G₀ G:ℂ→ℂ}{K₀ U₀:Set ℂ}(X:ModelChart G₀ K₀ U₀)
    {Lcap:ℝ}{Up:Set ℂ}(hUp:IsOpen Up)(hG:ContinuousOn G Up)
    (h0:(0:ℂ)∈Up)(hβ:G 0≠0)
    {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)
    (hKn:K.Nontrivial)(hK0:(0:ℂ)∈K)(hK1:(1:ℂ)∈K)
    (hKUp:((fun z:ℂ=>G 0*z) ''K)⊆Up)(hKQ:MapsTo G ((fun z:ℂ=>G 0*z) ''K) X.Q)
    {O:Set ℂ}(hO:IsOpen O)(hKO:((fun z:ℂ=>G 0*z) ''K)⊆O)(hOUp:O⊆Up)
    (H:ℂ≃ₜℂ)(β:BeltramiCoeff)(hH:IsQCAnalytic H β)(hH0:H 0=0)
    (hHImg:H ''((fun z:ℂ=>G 0*z) ''K)=filledJuliaSet d y)
    (hConj:∀z∈O,H (G z)=criticalIter d y (H z))
    (hAE:∀ᵐ z:ℂ,z∈((fun z:ℂ=>G 0*z) ''K)→DifferentiableAt ℂ H z)
    {n:ℕ→ℕ}(hp:∀j,3≤n j+1){c σ a:ℕ→ℂ}
    (hσ:∀j,σ j^(d-1)=(d:ℂ)^(n j))
    (hCopy:∀ᶠ j in atTop,Nonempty (PrimitiveCopyMember (p:=n j+1) hd (a j)))
    (hc:∀j,c j∈closure (X.openClass d (n j+1) (coeffScale d (n j) (σ j)) Lcap Up (a j)))
    (hConv:TendstoLocallyUniformlyOn (fun j=>actualReturn d (n j) (σ j) (c j)) G atTop Up),
    ∃Y∈T,∃s:ℕ→ℕ,Tendsto s atTop atTop∧∃l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop∧
      ∃F:CorridorFrame d Ymodel b B C' ρ',
        F.a=y∧fill F.L=(fun z:ℂ=>G 0*z) ''K∧
        EqOn F.P G (F.L.U∩Up)∧F.J=H∧
        JetCorridorFits F.L Y.val∧
        TendstoLocallyUniformlyOn (fun j=>actualReturn d (n (s j)) (σ (s j)) (c (s j))) F.P l F.L.U∧
      ∀ᶠ j in l,c (s j)∈Y.val.model.openClass d (n (s j)+1) (coeffScale d (n (s j)) (σ (s j)))
        Y.val.cap Y.val.Up (a (s j))∧jetError Y.val (actualReturn d (n (s j)) (σ (s j)) (c (s j)))<1)):=by
  obtain ⟨b,B,C,ρ,floor,hb,hB,hC,hρ,hρ1,hfloor,hLinked,hMarked,hAtlas⟩:=
    actual_common_degree_copy_corridor_jet_atlas_with_common_frame hd
  obtain ⟨Δ,ξ,hΔ,hξ,hHybrid,hPert⟩:=
    actual_common_hybrid_perturbation_room hd (C:=C) hb hB hρ hρ1
  refine ⟨b,B,C,ρ,floor,hb,hB,hC,hρ,hρ1,hfloor,Δ,ξ,hΔ,hξ,hLinked,hHybrid,hPert,?_,hMarked,?_⟩
  · intro Y hY hYM hClass
    exact actual_full_corridor_room_atlas hd hb hB hC.le hρ hρ1 hY hYM hClass floor
  · intro Y hY hYM hClass y hy0 hyB
    exact hAtlas hY hYM hClass y hy0
      (fun X=>Nonempty (RobustReverseBoundaryScalarDatum X Δ ξ))
      (fun X hLabel hJet=>actual_robust_reverse_boundary_scalar_good_radius hd X
        (hLabel.symm ▸ hyB) hJet hΔ hξ)
end GeneralMultibrot.ActualPrimitiveCommonDegreeRobustPerturbationAtlas
