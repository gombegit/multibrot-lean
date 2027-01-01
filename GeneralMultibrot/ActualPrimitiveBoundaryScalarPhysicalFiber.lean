/- Exact fixed scalar fiber on the actual whole weak-OO closure.
Both directions use the same physical copy parameter, same model
label, and the same elected projector. The graph→zero direction
uses the degree-only original linked-frame factory and uniform
same-core hybrid re-sewing, not a new model label. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarReverseSamples
public import GeneralMultibrot.ActualPrimitiveOriginalCopyLinkedCorridorFrameProvider
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Polynomial
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket GeneralMultibrot.ActualPrimitiveBoundaryScalarReverseSamples
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveOriginalCopyLinkedCorridorFrameProvider
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData (cap)
namespace GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
set_option maxHeartbeats 5000000

/-- The exact original-frame factory returned by the common-degree
atlas construction. This fixes the quantitative constants before all
physical copy samples, and retains the input marked core. -/
def CopyLinkedFrameFactory {d:ℕ}(hd:2≤d)(b B C ρ:ℝ):Prop:=
  ∀{Ymodel:Set ℂ}{n:ℕ}(hp:2≤n+1){c a σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)(hc:c∈multibrotSet d)
      (R:MarkedReturnData d (n+1) c)
      (hSep:∀i<n+1,∀j<n+1,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L))
      (hLink:∀U:Set ℂ,IsOpen U→littleFill R.L⊆U→Linked d (n+1) c U a)
      (Copy:PrimitiveCopyMember (p:=n+1) hd a)
      {m:ℂ}(hm:m∈Ymodel)
      (H:ℂ≃ₜℂ)(βH:BeltramiCoeff)(hH:IsQCAnalytic H βH)(hH0:H 0=0)
      (hHmap:H ''littleFill R.L=filledJuliaSet d m)
      {U:Set ℂ}(hU:IsOpen U)(hKU:littleFill R.L⊆U)
      (hHconj:∀z∈U,H ((criticalIter d c)^[n+1] z)=criticalIter d m (H z))
      (hHhy:∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ H z),
      ∃T:CorridorFrame d Ymodel b B C ρ,∃R':MarkedReturnData d (n+1) c,
        let α:=(scalePolynomial d n σ).eval c
        α≠0∧T.P=actualReturn d n σ c∧T.a=m∧
        T.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧T.L.V=(fun z:ℂ=>α*z) ''R'.L.V∧
        fill T.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧littleFill R'.L=littleFill R.L∧
        R'.L.V⊆ball (0:ℂ) 8∧
        (∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R'.L.U) R'.L.V)∧
        (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n+1) c U a)

/-- The exact same-label uniform hybrid-room provider. -/
def CorridorHybridFactory (d:ℕ)(b B C ρ Δ ξ:ℝ):Prop:=
  ∀{Y:Set ℂ}(hYM:Y⊆multibrotSet d)(T:CorridorFrame d Y b B C ρ),
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,
        IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''fill T.L=filledJuliaSet d T.a∧
        (∀ᵐ z:ℂ,z∈fill T.L→DifferentiableAt ℂ J z)∧
        (∀z,greenPotential d T.a (J z)<ξ→z∈T.L.U)∧
        (∀z,greenPotential d T.a (J z)<ξ→J (T.P z)=criticalIter d T.a (J z))

theorem actual_boundary_scalar_physical_fiber_eq
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)(X:JetChart d hd)
    (D:BoundaryScalarDatum X.toCopyCorridorRoomChart){Δ ξ:ℝ}(hRev:BoundaryScalarReverse D Δ ξ)
    {b B C ρ:ℝ}(hFactory:CopyLinkedFrameFactory hd b B C ρ)
    (hHybrid:CorridorHybridFactory d b B C ρ Δ ξ)
    (σ a:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(Copy:PrimitiveCopyMember (p:=n+1) hd a)
    {L:ℝ}(hCap:X.cap/2<L)(ha:‖(normalizedCriticalPolynomial d n σ).eval a‖<L)
    (hU:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a))
    {Y:Set ℂ}(hY:X.a∈Y)(hYM:Y⊆multibrotSet d):
    let V:=cap d X.a X.J.symm D.e
    ∃q:ℂ→Tan d V,∃W:Set ℂ,∃Ψ:ℂ→ℂ,
      IsOpen W∧closure (physicalOO (n:=n) X σ a L)⊆W∧
      W⊆domain (normalizedCriticalPolynomial d n σ) L a∧
      (∀c∈W,(scalePolynomial d n σ).eval c≠0)∧
      AnalyticOnNhd ℂ q W∧
      (∀c∈W,EqOn (fn (q c)) (actualReturn d n σ c) (closure V))∧
      (∀c∈W,q c∈ball D.p₀ D.r)∧
      AnalyticOnNhd ℂ Ψ W∧(∀c,Ψ c=D.Ψ (q c))∧
      (∀c∈closure (physicalOO (n:=n) X σ a L),Ψ c=0↔
        (c,X.a)∈ActualEligibleGraph (d:=d) (n:=n) X.model σ X.cap X.Up a Y):=by
  obtain ⟨q,W,Ψ,hW,hOW,hWU,hScale,hq,hEq,hBall,hΨ,hΨeq,hForward⟩:=
    actual_boundary_scalar_physical_zero_packet hd hp X D σ a hσ hCap ha hU hY
  refine ⟨q,W,Ψ,hW,hOW,hWU,hScale,hq,hEq,hBall,hΨ,hΨeq,?_⟩
  intro c hc
  refine ⟨hForward c hc,?_⟩
  intro hGraph
  have hGraphData:=hGraph
  obtain ⟨hy,hcOld,Wc,R,hRU,hRV,hM,hSep,hLink,J,β,hJ,hJ0,hMap,U,hOp,hKU,hConj,hAE⟩:=hGraphData
  obtain ⟨T,R',hSc,hPoly,hLabel,hFU,hFV,hFill,hSame,hRoom,hPhase,hLink'⟩:=
    hFactory (Ymodel:=Y) (by omega:2≤n+1) hσ hM R hSep hLink Copy hy J β hJ hJ0 hMap hOp hKU hConj hAE
  have hTrap:fill T.L⊆closure X.model.W:=by
    rw[hFill,hSame]
    rintro _ ⟨z,hz,rfl⟩
    apply Wc.trap
    rw[←hRU]
    exact littleFill_subset_U R.L hz
  have hZero:=actual_boundary_scalar_zero_of_physical_eligible_frame hd hp D hRev hYM hGraph T hPoly hLabel hTrap
    (hHybrid hYM T) (q c) (hEq c (hOW hc))
  rw[hΨeq c]
  exact hZero

end GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
