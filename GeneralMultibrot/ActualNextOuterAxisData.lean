/- Store the actual outer axes of one next-level physical flower as
a dependent package. No new chart choices are made when the package
is used in successive rounds or at the repeated zeroth phase. -/
module
public import GeneralMultibrot.ActualPhaseAFullAccessAxesCycle
public import GeneralMultibrot.ActualRingReindex
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalHyperbolic GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd

structure ActualNextOuterAxisData {d:ℕ}(hd:2≤d)(c a:ℂ)(Y K:Set ℂ)
    {r:ℕ}(T:Fin r→Set ℂ)(δ C mOuter HOuter:ℝ) where
  B:FilledEnd Y K
  b:ℂ
  D:DiskCoordinates B.D b
  p:ℂ→ℂ
  hp:Univ (physicalDomain (ball (0:ℂ) 1) (fun j=>D.ψ '' (B.H '' T j))) p
  hp0:p 0=D.ψ (B.H a)
  hSize:∀j,δ≤Metric.diam (D.ψ '' (B.H '' T j))
  ring:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' B.C)
  hRing:ring.h=B.h
  P:ℂ→ℂ
  h:ℝ
  hOuter:mOuter≤h∧h≤HOuter
  Θ:Fin r→ℝ
  hΘ:∀u,Θ u∈landingAngles d hd c a
  hCov:∀t∈landingAngles d hd c a,∃u,phaseAngle t=phaseAngle (Θ u)
  E:Fin r→ActualLiftedEnd p P h
  l:Fin r→ℂ→ℂ
  Λ:ℂ→ℂ
  hΛd:DifferentiableOn ℂ Λ (S ring.h)
  hΛm:MapsTo Λ (S ring.h) (S h)
  hΛp:∀z∈S ring.h,Λ (z+1)=Λ z-1
  hAcs:∀u,OuterAccessLift p ring.P ring.h (D.ψ∘B.H∘landedPhysicalRay hd c a (Θ u)) (l u)
  hEq:∀u,∀z∈S ring.h,l u z=(E u).T' (Λ z)
  hNear:∀u,∃w∈S ring.h,w.im=ring.h/2∧dd 0 (l u w)≤C

theorem actual_next_outer_axis_data {d r:ℕ}(hd:2≤d){c a:ℂ}{Y K:Set ℂ}
    (T:Fin r→Set ℂ){δ C mOuter HOuter:ℝ}(B:FilledEnd Y K){b:ℂ}(D:DiskCoordinates B.D b)
    {p:ℂ→ℂ}(hp:Univ (physicalDomain (ball (0:ℂ) 1) (fun j=>D.ψ '' (B.H '' T j))) p)
    (hp0:p 0=D.ψ (B.H a))(hSize:∀j,δ≤Metric.diam (D.ψ '' (B.H '' T j)))
    (Q:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' (B.H '' K)))(hQ:Q.h=B.h)
    {P:ℂ→ℂ}{h:ℝ}(hOuter:mOuter≤h∧h≤HOuter)(Θ:Fin r→ℝ)(hΘ:∀u,Θ u∈landingAngles d hd c a)
    (hCov:∀t∈landingAngles d hd c a,∃u,phaseAngle t=phaseAngle (Θ u))
    (E:Fin r→ActualLiftedEnd p P h)(l:Fin r→ℂ→ℂ)(Λ:ℂ→ℂ)
    (hΛd:DifferentiableOn ℂ Λ (S Q.h))(hΛm:MapsTo Λ (S Q.h) (S h))
    (hΛp:∀z∈S Q.h,Λ (z+1)=Λ z-1)
    (hAcs:∀u,OuterAccessLift p Q.P Q.h (D.ψ∘B.H∘landedPhysicalRay hd c a (Θ u)) (l u))
    (hEq:∀u,∀z∈S Q.h,l u z=(E u).T' (Λ z))
    (hNear:∀u,∃w∈S Q.h,w.im=Q.h/2∧dd 0 (l u w)≤C):
    ∃M:ActualNextOuterAxisData hd c a Y K T δ C mOuter HOuter,
      M.B=B∧M.p=p∧M.h=h:=by
  let Q':=actual_ring_reindex (congrArg (fun K'=>D.ψ '' K') B.HC) Q
  let M:ActualNextOuterAxisData hd c a Y K T δ C mOuter HOuter:=
    ⟨B,b,D,p,hp,hp0,hSize,Q',hQ,P,h,hOuter,Θ,hΘ,hCov,E,l,Λ,hΛd,hΛm,hΛp,hAcs,hEq,hNear⟩
  exact ⟨M,rfl,rfl,rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
