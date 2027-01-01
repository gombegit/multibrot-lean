/- A genuine regular physical boundary point, with its preselected
marked copy model, enters one chart of the common finite jet atlas.
The actual parameter is retained, the precise eligible graph label
is retained, and its observed jet error is small. -/
module
public import GeneralMultibrot.ActualPrimitiveCopyCorridorFitStrictEligible
public import GeneralMultibrot.ActualPrimitiveRegularCopyBoundaryLabel
public import GeneralMultibrot.ActualPrimitiveCommonDegreeCopyCorridorJetAtlas
public import GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Polynomial
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCommonDegreeCopyCorridorJetAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveCopyCorridorFitStrictEligible
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveRegularCopyBoundaryLabel
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale)
namespace GeneralMultibrot.ActualPrimitiveRegularCopyJetEligible
set_option maxHeartbeats 4000000

theorem actual_frame_jet_fit_is_physical_eligible {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {Y:Set ℂ}(hYM:Y⊆multibrotSet d){b B C ρ:ℝ}
    {a c σ:ℂ}(hc:‖c‖<4)
    {L:ℝ}(hU:c∈domain (normalizedCriticalPolynomial d n σ) L a)
    (hA:coeffScale d n σ c≠0)
    (R:MarkedReturnData d (n+1) c)
    (hRoom:R.L.V⊆ball (0:ℂ) 8)
    (hPhase:∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R.L.U) R.L.V)
    (hLink:∀W,IsOpen W→littleFill R.L⊆W→Linked d (n+1) c W a)
    (T:CorridorFrame d Y b B C ρ)
    (hP:T.P=actualReturn d n σ c)
    (hImage:T.L.U=(fun z:ℂ=>coeffScale d n σ c*z) ''R.L.U)
    (hFill:fill T.L=(fun z:ℂ=>coeffScale d n σ c*z) ''littleFill R.L)
    (X:JetChart d hd)(hFit:JetCorridorFits T.L X):
    c∈physicalOO (n:=n) X σ a L∧jetError X (actualReturn d n σ c)<1∧
      (c,T.a)∈ActualEligibleGraph (d:=d) (n:=n) X.model σ X.cap X.Up a Y:=by
  obtain ⟨hOO,hElig⟩:=actual_copy_corridor_frame_fit_strict_eligible hd hp hYM hc hA R hRoom hPhase hLink
    T hP hImage hFill X.toCopyCorridorRoomChart hFit.1
  exact ⟨⟨hOO,hU⟩,hP ▸ hFit.2,hElig⟩

theorem actual_regular_copy_label_enters_jet_atlas {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {Y:Set ℂ}(hYM:Y⊆multibrotSet d){b B C ρ:ℝ}
    {a c σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)(hc:c∈multibrotSet d)
    {L:ℝ}(hU:c∈domain (normalizedCriticalPolynomial d n σ) L a)
    (Copy:PrimitiveCopyMember (p:=n+1) hd a)
    (P:ActualRegularCopyLabelPacket (c:=c) hd Copy)(hP:P.model.a∈Y)
    (hFrame:
      ∃T:CorridorFrame d Y b B C ρ,∃R':MarkedReturnData d (n+1) c,
        let α:=(scalePolynomial d n σ).eval c
        α≠0∧T.P=actualReturn d n σ c∧T.a=P.model.a∧
        T.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧T.L.V=(fun z:ℂ=>α*z) ''R'.L.V∧
        fill T.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧littleFill R'.L=littleFill P.R.L∧
        R'.L.V⊆ball (0:ℂ) 8∧
        (∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R'.L.U) R'.L.V)∧
        (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n+1) c U a))
    {y:ℂ}{ε floor:ℝ}(hNear:dist P.model.a y<ε)
    (S:Finset {X:JetChart d hd//X.a=y∧floor<X.cap})
    (hAtlas:∀T:CorridorFrame d Y b B C ρ,dist T.a y<ε→∃X∈S,JetCorridorFits T.L X.val):
    ∃X∈S,c∈physicalOO (n:=n) X.val σ a L∧jetError X.val (actualReturn d n σ c)<1∧
      (c,P.model.a)∈ActualEligibleGraph (d:=d) (n:=n) X.val.model σ X.val.cap X.val.Up a Y:=by
  obtain ⟨T,R',hA,hPoly,hLabel,hFU,hFV,hFill,hSame,hRoom,hPhase,hLink⟩:=hFrame
  obtain ⟨X,hX,hFit⟩:=hAtlas T (hLabel.symm ▸ hNear)
  have hc4:‖c‖<4:=(mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd hc)).trans_lt (by norm_num)
  obtain ⟨hOO,hErr,hGraph⟩:=actual_frame_jet_fit_is_physical_eligible hd hp hYM hc4 hU hA R'
    hRoom hPhase hLink T hPoly hFU hFill X.val hFit
  exact ⟨X,hX,hOO,hErr,hLabel ▸ hGraph⟩

end GeneralMultibrot.ActualPrimitiveRegularCopyJetEligible
