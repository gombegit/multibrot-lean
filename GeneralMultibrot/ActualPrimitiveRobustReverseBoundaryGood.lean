/- Select the scalar height from the actual uniform reverse-class
theorem *before* constructing the projector. The one final shrunk
chart then carries both robust transverse and reverse data. No
second chart or fresh scalar is selected after atlas election.
Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarRobustTransversality
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarReverseSamples
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetRadiusShrink
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveBoundaryScalarRobustTransversality
open GeneralMultibrot.ActualPrimitiveBoundaryScalarReverseSamples
open GeneralMultibrot.ActualPrimitiveFixedChartBoundaryReverseRadius
namespace GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
set_option maxHeartbeats 6000000

structure RobustReverseBoundaryScalarDatum {d:ℕ}{hd:2≤d}
    (X:CopyCorridorRoomChart d hd)(Δ ξ:ℝ) extends RobustBoundaryScalarDatum X where
  revRadius:ℝ
  reverseMargin:X.model.R<revRadius
  reverseLarge:∀{F:ℂ→ℂ}{K:Set ℂ},IsPreconnected K→(0:ℂ)∈K→K⊆X.model.Q→MapsTo F K K→
    (∀z∈closure X.model.W,dist (F z) (X.G z)≤revRadius)→
    ∀{J:ℂ≃ₜℂ}{β:BeltramiCoeff},IsQCAnalytic J β→β.K≤Δ→J 0=0→
    J ''K=filledJuliaSet d X.a→(∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J z)→
    (∀z,greenPotential d X.a (J z)<ξ→J (F z)=criticalIter d X.a (J z))→
    ∀q:Tan d (cap d X.a X.J.symm datum.e),
      EqOn (fn q) F (closure (cap d X.a X.J.symm datum.e))→
      datum.P.proj q=tanRestrict datum.P.sub q
  reverse:BoundaryScalarReverse datum Δ ξ

theorem actual_robust_reverse_boundary_scalar_good_radius
    {d:ℕ}(hd:2≤d)(X:CopyCorridorRoomChart d hd)(hy:X.a∈frontier (multibrotSet d))
    (hJet:(deriv X.frame.source.φ 0)^d=X.frame.ω*deriv X.frame.target.φ 0)
    {Δ ξ:ℝ}(hΔ:1≤Δ)(hξ:0<ξ):
    ∃τ:ℝ,∃hτ:0<τ,∃hle:τ≤X.model.R,
      Nonempty (RobustReverseBoundaryScalarDatum (shrinkCopyCorridorChart X τ hτ hle) Δ ξ):=by
  obtain ⟨height,hHeight,hRev⟩:=actual_fixed_chart_boundary_reverse_radius hd X hy hΔ hξ
  obtain ⟨r,hr,hrR,D,hDh⟩:=actual_robust_boundary_scalar_good_radius_at_height hd X hy hJet hHeight
  let A:=D.datum
  let e₀:ℝ:=(A.c/(d:ℝ)+A.E)/2
  have hc0:A.c/(d:ℝ)<e₀:=by dsimp[e₀];linarith[A.cEd]
  have he0:e₀<A.E:=by dsimp[e₀];linarith[A.cEd]
  have he0b:e₀<A.b:=he0.trans (A.Eh.trans A.hb)
  have heH:A.E≤height:=by
    have he:A.E<A.ξext:=A.Eh.trans (A.hb.trans (A.bc.trans (A.ce.trans A.eξ)))
    exact he.le.trans (A.ξheight.le.trans_eq hDh)
  obtain ⟨r',hr',hr'R,hReverse⟩:=hRev
    (A.conjugateBase.mono subset_closure) A.base (A.room.trans subset_closure)
    A.apos A.aa A.cad A.bc hc0 he0 he0b heH A.χlow A.χmid A.χhigh A.P
  let τ:=min r (r'/2)
  have hτ:0<τ:=lt_min hr (half_pos hr')
  have hτR:τ≤X.model.R:=(min_le_left _ _).trans hrR
  have hτr:τ<r':=(min_le_right _ _).trans_lt (half_lt_self hr')
  have hτOp:τ<D.rOp:=(min_le_left _ _).trans_lt D.radiusOp
  have hτD:τ<A.r:=hτOp.trans_le D.rOpLe
  let B:BoundaryScalarDatum (shrinkCopyCorridorChart X τ hτ hτR):=
    ⟨A.boundary,A.jet,A.β,A.Hqc,A.H0,A.HAE,A.e,A.h,A.b,A.c,A.a',A.a,A.E,A.r,A.ξext,A.height,A.χ,
      A.Epos,A.Eh,A.hb,A.bc,A.ce,A.apos,A.aa,A.cad,A.cEd,A.χsmooth,A.χrange,A.χlow,A.χmid,A.χhigh,
      A.rpos,hτD,A.eξ,A.ξheight,A.room,A.extRoom,A.hol,A.conjugateJet,A.p₀,A.base,A.conjugateBase,A.P,A.Ψ,A.α,
      A.analytic,A.zero,A.literal,A.transverse,A.fixed,A.rP⟩
  let E:RobustBoundaryScalarDatum (shrinkCopyCorridorChart X τ hτ hτR):=
    ⟨B,D.rOp,hτOp,D.rOpLe,D.transverseAll⟩
  refine ⟨τ,hτ,hτR,⟨⟨E,r',hτr,hReverse,?_⟩⟩⟩
  intro F K hK hK0 hKQ hInv hClose J β hJ hJK hJ0 hMap hAE hConj q hEq
  exact hReverse hK hK0 hKQ hInv
    (fun z hz=>(hClose z hz).trans hτr.le)
    hJ hJK hJ0 hMap hAE hConj q hEq

end GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
