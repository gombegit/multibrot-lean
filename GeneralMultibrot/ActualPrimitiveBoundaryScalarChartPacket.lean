/- Own fixed-label scalar data of one genuine boundary jet chart.
The exact projection, bands, linear residual and physical analytic
operating domain are retained. The robust radius is lowered once
before the finite atlas is selected. -/
module
public import GeneralMultibrot.ActualPrimitiveRecoveredBoundaryOwnScalar
public import GeneralMultibrot.ActualPrimitiveCopyCorridorJetRadiusShrink
public import GeneralMultibrot.ActualPrimitiveJetChartScalarDomain
public import GeneralMultibrot.ActualPrimitiveWeakProjectorZeroEligibleGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Polynomial
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits GeneralMultibrot.ActualPrimitiveCopyCorridorJetRadiusShrink
open GeneralMultibrot.ActualPrimitiveRecoveredBoundaryOwnScalar
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveJetChartScalarDomain
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveWeakProjectorZeroEligibleGraph
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale)
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
set_option autoImplicit false
set_option maxHeartbeats 5000000

structure BoundaryScalarDatum {d:ℕ}{hd:2≤d}(X:CopyCorridorRoomChart d hd) where
  boundary:X.a∈frontier (multibrotSet d)
  jet:(deriv X.frame.source.φ 0)^d=X.frame.ω*deriv X.frame.target.φ 0
  β:BeltramiCoeff
  Hqc:IsQCAnalytic X.J.symm β
  H0:X.J.symm 0=0
  HAE:∀ᵐ z:ℂ,z∈filledJuliaSet d X.a→DifferentiableAt ℂ X.J.symm z
  e:ℝ
  h:ℝ
  b:ℝ
  c:ℝ
  a':ℝ
  a:ℝ
  E:ℝ
  r:ℝ
  ξext:ℝ
  height:ℝ
  χ:ℂ→ℝ
  Epos:0<E
  Eh:E<h
  hb:h<b
  bc:b<c
  ce:c<e
  apos:0<a'
  aa:a'<a
  cad:a<c/(d:ℝ)
  cEd:c/(d:ℝ)<E
  χsmooth:ContDiff ℝ 1 χ
  χrange:∀z,χ z∈Icc (0:ℝ) 1
  χlow:∀z,matedGreen d X.a X.J.symm z≤a'→χ z=0
  χmid:∀z,matedGreen d X.a X.J.symm z∈Icc a b→χ z=1
  χhigh:∀z,c≤matedGreen d X.a X.J.symm z→χ z=0
  rpos:0<r
  radiusSmall:X.model.R<r
  eξ:e<ξext
  ξheight:ξext<height
  room:closure (cap d X.a X.J.symm e)⊆X.model.W
  extRoom:cap d X.a X.J.symm ξext⊆X.O
  hol:DifferentiableOn ℂ (conjugateIter d X.a X.J.symm) (cap d X.a X.J.symm ξext)
  conjugateJet:iteratedDeriv d (conjugateIter d X.a X.J.symm) (X.J.symm 0)=(d.factorial:ℂ)
  p₀:Tan d (cap d X.a X.J.symm e)
  base:EqOn (fn p₀) X.G (closure (cap d X.a X.J.symm e))
  conjugateBase:EqOn (fn p₀) (conjugateIter d X.a X.J.symm) (closure (cap d X.a X.J.symm e))
  P:Projection d X.a X.J.symm (cap d X.a X.J.symm e) p₀ a' a h b c E χ
  Ψ:Tan d (cap d X.a X.J.symm e)→ℂ
  α:Tan d (cap d X.a X.J.symm E)→L[ℂ]ℂ
  analytic:AnalyticOnNhd ℂ Ψ (ball p₀ r)
  zero:Ψ p₀=0
  literal:∀q,Ψ q=α (tanRestrict P.sub q-P.proj q)
  transverse:∀{Z:Set ℂ},Bornology.IsBounded Z→∀hV:cap d X.a X.J.symm e⊆Z,
    (fderiv ℂ Ψ p₀).comp (tanRestrict hV)≠0
  fixed:∀q∈ball p₀ r,Ψ q=0↔P.proj q=tanRestrict P.sub q
  rP:r≤P.ε

theorem actual_boundary_scalar_good_radius_at_height {d:ℕ}(hd:2≤d)(X:CopyCorridorRoomChart d hd)
    (hy:X.a∈frontier (multibrotSet d))
    (hJet:(deriv X.frame.source.φ 0)^d=X.frame.ω*deriv X.frame.target.φ 0)
    {height:ℝ}(hHeight:0<height):
    ∃τ:ℝ,∃hτ:0<τ,∃hle:τ≤X.model.R,
      ∃D:BoundaryScalarDatum (shrinkCopyCorridorChart X τ hτ hle),D.height=height:=by
  obtain ⟨β,hH,hH0,hAE,e,h,b,c,a',a,E,r,ξext,χ,hE,hEh,hhb,hbc,hce,ha',haa,hcad,hcEd,
    hχ,hχrange,hχlow,hχmid,hχhigh,hr,heξ,hξheight,hRoom,hExt,hHol,hConjJet,p₀,hBase,hConjBase,P,Ψ,α,hΨ,hZero,hLiteral,hTrans,hFix,hrP⟩:=
    actual_recovered_boundary_own_scalar hd X hy hJet hHeight
  let τ:=min X.model.R (r/2)
  have hτ:0<τ:=lt_min X.model.Rpos (half_pos hr)
  have hle:τ≤X.model.R:=min_le_left _ _
  have hτρ:τ<r:=(min_le_right _ _).trans_lt (half_lt_self hr)
  exact ⟨τ,hτ,hle,⟨hy,hJet,β,hH,hH0,hAE,e,h,b,c,a',a,E,r,ξext,height,χ,
    hE,hEh,hhb,hbc,hce,ha',haa,hcad,hcEd,hχ,hχrange,hχlow,hχmid,hχhigh,
    hr,hτρ,heξ,hξheight,hRoom,hExt,hHol,hConjJet,p₀,hBase,hConjBase,P,Ψ,α,hΨ,hZero,hLiteral,hTrans,hFix,hrP⟩,rfl⟩

theorem actual_boundary_scalar_good_radius {d:ℕ}(hd:2≤d)(X:CopyCorridorRoomChart d hd)
    (hy:X.a∈frontier (multibrotSet d))
    (hJet:(deriv X.frame.source.φ 0)^d=X.frame.ω*deriv X.frame.target.φ 0):
    ∃τ:ℝ,∃hτ:0<τ,∃hle:τ≤X.model.R,
      Nonempty (BoundaryScalarDatum (shrinkCopyCorridorChart X τ hτ hle)):=by
  obtain ⟨τ,hτ,hle,D,_⟩:=actual_boundary_scalar_good_radius_at_height hd X hy hJet (height:=1) zero_lt_one
  exact ⟨τ,hτ,hle,⟨D⟩⟩

theorem actual_boundary_scalar_physical_zero_packet
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)(X:JetChart d hd)
    (D:BoundaryScalarDatum X.toCopyCorridorRoomChart)
    (σ a:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)
    {L:ℝ}(hCap:X.cap/2<L)(ha:‖(normalizedCriticalPolynomial d n σ).eval a‖<L)
    (hU:IsOpen (domain (normalizedCriticalPolynomial d n σ) L a))
    {Y:Set ℂ}(hY:X.a∈Y):
    let V:=cap d X.a X.J.symm D.e
    ∃q:ℂ→Tan d V,∃W:Set ℂ,∃Ψ:ℂ→ℂ,
      IsOpen W∧closure (physicalOO (n:=n) X σ a L)⊆W∧
      W⊆domain (normalizedCriticalPolynomial d n σ) L a∧
      (∀c∈W,(scalePolynomial d n σ).eval c≠0)∧
      AnalyticOnNhd ℂ q W∧
      (∀c∈W,EqOn (fn (q c)) (actualReturn d n σ c) (closure V))∧
      (∀c∈W,q c∈ball D.p₀ D.r)∧
      AnalyticOnNhd ℂ Ψ W∧(∀c,Ψ c=D.Ψ (q c))∧
      (∀c∈closure (physicalOO (n:=n) X σ a L),Ψ c=0→
        (c,X.a)∈ActualEligibleGraph (d:=d) (n:=n) X.model σ X.cap X.Up a Y):=by
  let V:=cap d X.a X.J.symm D.e
  have he:0<D.e:=D.Epos.trans (D.Eh.trans (D.hb.trans (D.bc.trans D.ce)))
  have hVb:Bornology.IsBounded V:=(GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice.actual_mated_open_cap hd X.connectedLabel X.J.symm he).2.2.1
  have hVW:closure V⊆closure X.model.W:=D.room.trans subset_closure
  obtain ⟨q,W,Ψ,hW,hOW,hWU,hScale,hq,hEq,hQBall,hΨ,hΨeq⟩:=
    actual_jet_chart_scalar_domain hd hp X hVb hVW D.p₀ D.base D.radiusSmall
      D.Ψ D.analytic σ a hσ hCap ha hU
  refine ⟨q,W,Ψ,hW,hOW,hWU,hScale,hq,hEq,hQBall,hΨ,hΨeq,?_⟩
  intro c hc hZero
  have hcW:=hOW hc
  have hcOld:c∈closure (X.model.openClass d (n+1) (coeffScale d n σ) X.cap X.Up a):=
    closure_mono inter_subset_left hc
  have hBall:q c∈ball D.p₀ D.P.ε:=ball_subset_ball D.rP (hQBall c hcW)
  have hFix:D.P.proj (q c)=tanRestrict D.P.sub (q c):=
    (D.fixed (q c) (hQBall c hcW)).1 ((hΨeq c) ▸ hZero)
  have hVQ:V⊆X.model.Q:=
    subset_closure.trans (D.room.trans (subset_closure.trans X.model.WQ))
  exact actual_weak_projector_fixed_zero_is_eligible hd hp X.model σ X.cap X.Up a c hcOld
    hY X.connectedLabel (D.Epos.trans (D.Eh.trans (D.hb.trans D.bc))) D.Epos D.P hVQ hBall
    (hEq c hcW) hFix

end GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
