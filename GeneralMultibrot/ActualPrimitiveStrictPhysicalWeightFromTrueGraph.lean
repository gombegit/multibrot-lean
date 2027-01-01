/- Strict scalar root order needs no fresh compact sequence recovery:
the exact elected physical scalar fiber already supplies its actual
marked return and hybrid. The common original-frame factory retains
precisely that little fill; the actual weak trap puts it in the old
Q. Use the pre-elected perturbation packet and true tiny canonical
weight comparison on the same physical parameter. -/
module
public import GeneralMultibrot.ActualPrimitiveElectedStrictPhysicalCanonicalWeight
public import GeneralMultibrot.ActualPrimitiveCommonHybridPerturbationRoom
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
open GeneralMultibrot.ActualPrimitiveBoundaryScalarPhysicalFiber
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
open GeneralMultibrot.ActualPrimitiveFiniteAtlasEligibleUnion
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveCommonHybridPerturbationRoom
open GeneralMultibrot.ActualPrimitiveElectedStrictPhysicalCanonicalWeight
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualPrimitiveStrictPhysicalWeightFromTrueGraph
set_option maxHeartbeats 5500000

theorem actual_strict_physical_weight_from_true_graph
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    (Z:JetChart d hd){Δ ξ:ℝ}(D:RobustReverseBoundaryScalarDatum Z.toCopyCorridorRoomChart Δ ξ)
    {b B C ρ:ℝ}(hρ:ρ<1)(R: PerturbationRoom (d:=d) b B ρ Δ ξ)
    (hFactory:CopyLinkedFrameFactory hd b B C ρ)
    (σ a:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(Copy:PrimitiveCopyMember (p:=n+1) hd a)
    (L:ℝ){Y:Set ℂ}(hYM:Y⊆multibrotSet d)
    (P:PhysicalScalarPacket (n:=n) Z D.datum σ a L Y)
    {c:ℂ}(hc:c∈physicalOO (n:=n) Z σ a L)(hZero:P.Ψ c=0):
    ∃W:BoundaryPhysicalWeight d n σ c Z.a,W.weight=analyticOrderNatAt P.Ψ c:=by
  have hChart:(c,Z.a)∈chartGraph (n:=n) Z σ a L Y:=(P.exactFiber c (subset_closure hc)).1 hZero
  obtain ⟨hy,hcOld,Wc,Rold,hRU,hRV,hM,hSep,hLink,J,β,hJ,hJ0,hMap,U,hU,hKU,hConj,hAE⟩:=hChart.1
  obtain ⟨T,R',hSc,hPoly,hLabel,hFU,hFV,hFill,hSame,hRoom,hPhase,hLink'⟩:=
    hFactory (Ymodel:=Y) (by omega:2≤n+1) hσ hM Rold hSep hLink Copy hy J β hJ hJ0 hMap hU hKU hConj hAE
  have hKQ:fill T.L⊆Z.model.Q:=by
    rw[hFill,hSame]
    rintro _ ⟨z,hz,rfl⟩
    apply Z.model.WQ
    apply Wc.trap
    rw[←hRU]
    exact littleFill_subset_U Rold.L hz
  have hCut:∀z∈closure T.L.U,‖T.L.target.ψ z‖≤ρ:=by
    have hCompact:IsCompact (T.L.target.φ ''closedBall (0:ℂ) ρ):=
      (isCompact_closedBall _ _).image_of_continuousOn
        (T.L.target.φd.continuousOn.mono (closedBall_subset_ball hρ))
    have hCl:closure T.L.U⊆T.L.target.φ ''closedBall (0:ℂ) ρ:=
      closure_minimal T.nest hCompact.isClosed
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hCl hz
    rw[T.L.target.right w (closedBall_subset_ball hρ hw)]
    exact mem_closedBall_zero_iff.1 hw
  obtain ⟨M,hML,hMV,hFillM,hBound,hSource,hTarget⟩:=R.compactFrame T.L hCut T.fLo T.gHi
  have hσpos:0<R.σ:=by linarith[R.sigmaHalf]
  exact actual_elected_strict_physical_canonical_weight hd hp Z D σ a hσ L P hc T hLabel Z.nonzeroLabel
    (fun z _=>congrFun hPoly z) hKQ M hML hFillM hσpos R.sigmaLt R.rhoNonneg R.rhoSmall
    R.sigmaHalf R.sigmaLt R.rhoSmall R.bPos R.MPos hBound hSource hTarget
    (R.resew (hYM hy))

end GeneralMultibrot.ActualPrimitiveStrictPhysicalWeightFromTrueGraph
