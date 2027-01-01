/- The true finite union of weak eligible chart graphs on ONE
physical primitive copy. Every eligible point of this compact graph
has an open strict chart representative, even when its original
representative was on the chart's artificial frontier. The strict
representative is obtained from the actual marked return and hybrid,
not by extending the old chart or moving the physical parameter. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
public import GeneralMultibrot.ActualPrimitiveRegularCopyJetEligible
public import GeneralMultibrot.ActualPrimitiveWeakCopyCorridorCompactGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Polynomial
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
open GeneralMultibrot.ActualPrimitiveRegularCopyJetEligible
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveWeakCopyCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
namespace GeneralMultibrot.ActualPrimitiveFiniteAtlasEligibleUnion
set_option maxHeartbeats 5000000

def chartGraph {d n:ℕ}{hd:2≤d}(X:JetChart d hd)(σ a:ℂ)(L:ℝ)(Y:Set ℂ):Set (ℂ × ℂ):=
    ActualEligibleGraph (d:=d) (n:=n) X.model σ X.cap X.Up a Y ∩
    Prod.fst ⁻¹' closure (physicalOO (n:=n) X σ a L)

def atlasGraph {d n:ℕ}{hd:2≤d}{I:Type*}(S:I→JetChart d hd)(σ a:ℂ)(L:ℝ)(Y:Set ℂ):Set (ℂ × ℂ):=
    ⋃i, chartGraph (n:=n) (S i) σ a L Y

theorem actual_finite_atlas_eligible_union
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1){I:Type*}[Finite I]
    (S:I→JetChart d hd)
    {b B C ρ:ℝ}(hFactory:CopyLinkedFrameFactory hd b B C ρ)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    (hCover:∀T:CorridorFrame d Y b B C ρ,∃i,JetCorridorFits T.L (S i))
    (σ a:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(Copy:PrimitiveCopyMember (p:=n+1) hd a)
    (L:ℝ)(hCap:∀i,(S i).cap/2<L)
    (ha:‖(normalizedCriticalPolynomial d n σ).eval a‖<L)
    (hU:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a)):
    IsCompact (atlasGraph (n:=n) S σ a L Y) ∧
    ∀c y,(c,y)∈atlasGraph (n:=n) S σ a L Y→
      ∃i,c∈physicalOO (n:=n) (S i) σ a L∧
        jetError (S i) (actualReturn d n σ c)<1∧
        (c,y)∈ActualEligibleGraph (d:=d) (n:=n) (S i).model σ (S i).cap (S i).Up a Y:=by
  constructor
  · apply isCompact_iUnion
    intro i
    have hΓ:=actual_copy_eligible_graph_compact hd hp (S i).model σ hσ (S i).cap (S i).Up a Copy hY hYM hClass
    exact hΓ.inter_right (isClosed_closure.preimage continuous_fst)
  · intro c y hΓ
    obtain ⟨i,hi⟩:=mem_iUnion.1 hΓ
    have hUmem:c∈domain (normalizedCriticalPolynomial d n σ) L a:=
      (actual_physicalOO_geometry hd hp (S i) σ a (hCap i) ha hU).2.2.1 hi.2
    obtain ⟨hy,hcOld,Wc,R,hRU,hRV,hM,hSep,hLink,J,β,hJ,hJ0,hMap,U,hOp,hKU,hConj,hAE⟩:=hi.1
    obtain ⟨T,R',hSc,hPoly,hLabel,hFU,hFV,hFill,hSame,hRoom,hPhase,hLink'⟩:=
      hFactory (Ymodel:=Y) (by omega:2≤n+1) hσ hM R hSep hLink Copy hy J β hJ hJ0 hMap hOp hKU hConj hAE
    obtain ⟨k,hFit⟩:=hCover T
    have hc4:‖c‖<4:=(mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd hM)).trans_lt (by norm_num)
    obtain ⟨hOO,hErr,hGraph⟩:=actual_frame_jet_fit_is_physical_eligible hd hp hYM hc4 hUmem hSc R'
      hRoom hPhase hLink' T hPoly hFU hFill (S k) hFit
    change T.a=y at hLabel
    exact ⟨k,hOO,hErr,hLabel ▸ hGraph⟩

end GeneralMultibrot.ActualPrimitiveFiniteAtlasEligibleUnion
