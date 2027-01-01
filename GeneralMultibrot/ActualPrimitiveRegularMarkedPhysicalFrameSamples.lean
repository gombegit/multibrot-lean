/- The complete selected finite boundary atlas local patch adapter.
Both hSelectSeq and hTransSeq are constructed using the same actual
Good charts, selected marked regular boundary frames, common recovered
frame and literal physical scalar packets. The only inputs from the
global heterogeneous weighted census are candidate membership and
STRICT root order. Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveElectedAtlasBothSequencePatch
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
open GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualPrimitiveLinkedPaths (Linked)
namespace GeneralMultibrot.ActualPrimitiveRegularMarkedPhysicalFrameSamples

theorem actual_regular_marked_physical_frame_samples
    {d:ℕ}(hd:2≤d){b B C ρ:ℝ}
    (hMarked:(∀{Ymodel:Set ℂ}{n:ℕ}(hp:2≤n+1){c a σ y:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)(hc:c∈multibrotSet d)
      (R:MarkedReturnData d (n+1) c)
      (hSep:∀i<n+1,∀j<n+1,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L))
      (hLink:∀U:Set ℂ,IsOpen U→littleFill R.L⊆U→Linked d (n+1) c U a)
      (Copy:PrimitiveCopyMember (p:=n+1) hd a)
      (hy:y∈criticalIter d c ''littleFill R.L)(hRep:1<‖cycleMultiplier d c y (n+1)‖)
      {A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^(n+1))=phaseAngle A)
      (M:GlobalMarkedModel (y:=y) hd R A)(hM:M.a∈Ymodel),
      ∃T:CorridorFrame d Ymodel b B C ρ,∃R':MarkedReturnData d (n+1) c,
        let α:=(scalePolynomial d n σ).eval c
        α≠0∧T.P=actualReturn d n σ c∧T.a=M.a∧
        T.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧T.L.V=(fun z:ℂ=>α*z) ''R'.L.V∧
        fill T.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧littleFill R'.L=littleFill R.L∧
        R'.L.V⊆ball (0:ℂ) 8∧
        (∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R'.L.U) R'.L.V)∧
        (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n+1) c U a)))
    {S:Type*}(n:S→ℕ)(hp:∀u,2≤n u+1)(σ a:S→ℂ)
    (hs:∀u,(σ u)^(d-1)=(d:ℂ)^(n u))
    (Copy:∀u,PrimitiveCopyMember (p:=n u+1) hd (a u))
    (T:S→Type*)(point:∀u,T u→ℂ)
    (hc:∀u z,point u z∈multibrotSet d)
    (P:∀u z,ActualRegularCopyLabelPacket (c:=point u z) hd (Copy u))
    {Y:Set ℂ}(hBY:frontier (multibrotSet d)⊆Y):
    ∀u (z:T u),∃F:CorridorFrame d Y b B C ρ,∃R':MarkedReturnData d (n u+1) (point u z),
      let α:=(scalePolynomial d (n u) (σ u)).eval (point u z)
      α≠0∧F.P=actualReturn d (n u) (σ u) (point u z)∧F.a=(P u z).model.a∧
      F.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧
      fill F.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧R'.L.V⊆ball (0:ℂ) 8∧
      (∀i,0 < i → i<n u+1→Disjoint ((criticalIter d (point u z))^[i] ''R'.L.U) R'.L.V)∧
      (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n u+1) (point u z) U (a u)):=by
  intro u z
  let Q:=P u z
  obtain ⟨F,R',hα,hPoly,hLab,hU,_,hFill,_,hRoom,hPhase,hLink⟩:=
    hMarked (hp u) (hs u) (hc u z) Q.R Q.phases Q.linked (Copy u)
      Q.valueMark Q.rep Q.rayA (Copy u).angleA Q.model (hBY Q.boundary)
  exact ⟨F,R',hα,hPoly,hLab,hU,hFill,hRoom,hPhase,hLink⟩

end GeneralMultibrot.ActualPrimitiveRegularMarkedPhysicalFrameSamples
