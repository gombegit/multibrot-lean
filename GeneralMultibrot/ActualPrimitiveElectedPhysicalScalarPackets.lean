/- Every elected robust/reverse boundary chart has one literal
analytic physical scalar on its entire weak physical chart closure.
The normalized return and the canonical projector are fixed once,
and the exact zero fiber is the corresponding component of the
global true graph, not an independently chosen straightening. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonDegreeRobustReverseJetAtlas
public import GeneralMultibrot.ActualPrimitiveFiniteAtlasEligibleUnion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Polynomial
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveBoundaryScalarRobustTransversality
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveFiniteAtlasEligibleUnion
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData (cap)
namespace GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
set_option maxHeartbeats 5000000

structure PhysicalScalarPacket {d n:ℕ}{hd:2≤d}
    (X:JetChart d hd)(D:BoundaryScalarDatum X.toCopyCorridorRoomChart)
    (σ a:ℂ)(L:ℝ)(Y:Set ℂ) where
  q:ℂ→Tan d (cap d X.a X.J.symm D.e)
  W:Set ℂ
  Ψ:ℂ→ℂ
  openW:IsOpen W
  room:closure (physicalOO (n:=n) X σ a L)⊆W
  component:W⊆domain (normalizedCriticalPolynomial d n σ) L a
  scale:∀c∈W,(scalePolynomial d n σ).eval c≠0
  analyticq:AnalyticOnNhd ℂ q W
  eqReturn:∀c∈W,EqOn (fn (q c)) (actualReturn d n σ c) (closure (cap d X.a X.J.symm D.e))
  opBall:∀c∈W,q c∈ball D.p₀ D.r
  analytic:AnalyticOnNhd ℂ Ψ W
  literal:∀c,Ψ c=D.Ψ (q c)
  exactFiber:∀c∈closure (physicalOO (n:=n) X σ a L),Ψ c=0↔(c,X.a)∈chartGraph (n:=n) X σ a L Y

theorem actual_elected_physical_scalar_packet
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    (X:JetChart d hd){Δ ξ:ℝ}(D:RobustReverseBoundaryScalarDatum X.toCopyCorridorRoomChart Δ ξ)
    {b B C ρ:ℝ}(hFactory:CopyLinkedFrameFactory hd b B C ρ)
    (hHybrid:CorridorHybridFactory d b B C ρ Δ ξ)
    (σ a:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(Copy:PrimitiveCopyMember (p:=n+1) hd a)
    {L:ℝ}(hCap:X.cap/2<L)(ha:‖(normalizedCriticalPolynomial d n σ).eval a‖<L)
    (hU:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a))
    {Y:Set ℂ}(hY:X.a∈Y)(hYM:Y⊆multibrotSet d):
    Nonempty (PhysicalScalarPacket (n:=n) X D.datum σ a L Y):=by
  obtain ⟨q,W,Ψ,hW,hRoom,hComp,hSc,hq,hEq,hBall,hΨ,hLit,hFiber⟩:=
    actual_boundary_scalar_physical_fiber_eq hd hp X D.datum D.reverse hFactory hHybrid σ a hσ Copy hCap ha hU hY hYM
  refine ⟨⟨q,W,Ψ,hW,hRoom,hComp,hSc,hq,hEq,hBall,hΨ,hLit,?_⟩⟩
  intro c hc
  constructor
  · intro hz
    exact ⟨(hFiber c hc).1 hz,hc⟩
  · intro hz
    exact (hFiber c hc).2 hz.1

end GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
