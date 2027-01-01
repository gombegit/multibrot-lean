/- The exact reverse fixed-class property of a selected boundary
scalar. A single positive radius is chosen before atlas election.
It applies to actual original eligible points AND actual recovered
limit frames with the common degree-only quantitative bounds. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
public import GeneralMultibrot.ActualPrimitiveUniformCorridorHybridRoom
public import GeneralMultibrot.ActualPrimitiveFixedChartBoundaryReverseRadius
public import GeneralMultibrot.ActualPrimitiveChartNorm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Polynomial
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveUniformCorridorHybridRoom
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData (cap)
open GeneralMultibrot.ActualPrimitiveChartNorm
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale)
namespace GeneralMultibrot.ActualPrimitiveBoundaryScalarReverseSamples
set_option maxHeartbeats 5000000

def BoundaryScalarReverse {d:ℕ}{hd:2≤d}{X:CopyCorridorRoomChart d hd}
    (D:BoundaryScalarDatum X)(Δ ξ:ℝ):Prop:=
    ∀{F:ℂ→ℂ}{K:Set ℂ},IsPreconnected K→(0:ℂ)∈K→K⊆X.model.Q→MapsTo F K K→
      (∀z∈closure X.model.W,dist (F z) (X.G z)≤X.model.R)→
      ∀{J:ℂ≃ₜℂ}{β:BeltramiCoeff},IsQCAnalytic J β→β.K≤Δ→J 0=0→
      J ''K=filledJuliaSet d X.a→(∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J z)→
      (∀z,greenPotential d X.a (J z)<ξ→J (F z)=criticalIter d X.a (J z))→
      ∀q:Tan d (cap d X.a X.J.symm D.e),
        EqOn (fn q) F (closure (cap d X.a X.J.symm D.e))→
        D.P.proj q=tanRestrict D.P.sub q

theorem actual_boundary_scalar_zero_of_corridor_frame {d:ℕ}(hd:2≤d)
    {X:CopyCorridorRoomChart d hd}(D:BoundaryScalarDatum X){Δ ξ:ℝ}
    (hRev:BoundaryScalarReverse D Δ ξ)
    {b B C ρ:ℝ}{Y:Set ℂ}(hYM:Y⊆multibrotSet d)
    (T:CorridorFrame d Y b B C ρ)(hLabel:T.a=X.a)
    (hHybrid:
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,
        IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''fill T.L=filledJuliaSet d T.a∧
        (∀ᵐ z:ℂ,z∈fill T.L→DifferentiableAt ℂ J z)∧
        (∀z,greenPotential d T.a (J z)<ξ→z∈T.L.U)∧
        (∀z,greenPotential d T.a (J z)<ξ→J (T.P z)=criticalIter d T.a (J z)))
    (hKQ:fill T.L⊆X.model.Q)
    (hNear:∀z∈closure X.model.W,dist (T.P z) (X.G z)≤X.model.R)
    (q:Tan d (cap d X.a X.J.symm D.e))
    (hEq:EqOn (fn q) T.P (closure (cap d X.a X.J.symm D.e))):
    D.Ψ q=0:=by
  obtain ⟨J,β,hJ,hJK,hJ0,hMap,hAE,hRoom,hConj⟩:=hHybrid
  have hKc:IsPreconnected (fill T.L):=by
    have he:fill T.L=J.symm ''filledJuliaSet d T.a:=by rw[←hMap,image_image];simp
    rw[he]
    exact ((connected_filledJulia_and_boundary hd (hYM T.label)).1.isPreconnected).image _ J.symm.continuous.continuousOn
  have hInv:MapsTo T.P (fill T.L) (fill T.L):=by
    intro z hz k
    rw[←iterate_succ_apply]
    exact hz (k+1)
  have hFix:=hRev hKc T.zero hKQ hInv hNear hJ hJK hJ0
    (hLabel ▸ hMap) hAE
    (fun z hz=>by rw[←hLabel] at hz ⊢;exact hConj z hz) q hEq
  have hQNear:‖q-D.p₀‖≤X.model.R:=by
    apply tan_dist_le X.model.Rpos.le
    intro z hz
    rw[hEq hz,D.base hz]
    exact (by simpa only[dist_eq_norm] using hNear z (subset_closure (D.room hz)))
  have hQBall:q∈ball D.p₀ D.r:=mem_ball.2 (by rw[dist_eq_norm];exact hQNear.trans_lt D.radiusSmall)
  exact (D.fixed q hQBall).2 hFix

theorem actual_boundary_scalar_zero_of_physical_eligible_frame {d n:ℕ}(hd:2≤d)
    (hp:3≤n+1){X:JetChart d hd}(D:BoundaryScalarDatum X.toCopyCorridorRoomChart)
    {Δ ξ:ℝ}(hRev:BoundaryScalarReverse D Δ ξ)
    {Y:Set ℂ}(hYM:Y⊆multibrotSet d){b B C ρ:ℝ}
    {c a σ:ℂ}(hGraph:(c,X.a)∈ActualEligibleGraph (d:=d) (n:=n) X.model σ X.cap X.Up a Y)
    (T:CorridorFrame d Y b B C ρ)(hP:T.P=actualReturn d n σ c)(hm:T.a=X.a)
    (hTrap:fill T.L⊆closure X.model.W)
    (hHybrid:
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,
        IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''fill T.L=filledJuliaSet d T.a∧
        (∀ᵐ z:ℂ,z∈fill T.L→DifferentiableAt ℂ J z)∧
        (∀z,greenPotential d T.a (J z)<ξ→z∈T.L.U)∧
        (∀z,greenPotential d T.a (J z)<ξ→J (T.P z)=criticalIter d T.a (J z)))
    (q:Tan d (cap d X.a X.J.symm D.e))
    (hEq:EqOn (fn q) (actualReturn d n σ c) (closure (cap d X.a X.J.symm D.e))):
    D.Ψ q=0:=by
  obtain ⟨hY,hc,W,_⟩:=hGraph
  have hNear:∀z∈closure X.model.W,dist (T.P z) (X.G z)≤X.model.R:=by
    intro z hz
    rw[hP]
    exact (actual_chart_norm_pointwise d (n+1) (coeffScale d n σ) X.G
      (closure X.model.W) X.model.Wcompact X.model.gcont c X.model.Rpos.le).1 W.near z hz
  exact actual_boundary_scalar_zero_of_corridor_frame hd D hRev hYM T hm hHybrid
    (hTrap.trans X.model.WQ) hNear q (by rw[hP];exact hEq)

end GeneralMultibrot.ActualPrimitiveBoundaryScalarReverseSamples
