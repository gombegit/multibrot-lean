/- One original normalized physical bush chart, containing BOTH
the inner parent-petal axes and the outer access axes. The outer
view at one level and inner view at that level for the next step
must come from this same object, not separate choices of charts. -/
module
public import GeneralMultibrot.ActualNextOuterAxisData
public import GeneralMultibrot.ActualPhaseAFullAccessAxesCycle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd

structure ActualFullBushAxisData {d q:ℕ}(hd:2≤d)(hq:2≤q)(c a:ℂ)(Y K:Set ℂ)(F:ℂ→ℂ)
    (T Q:Fin q→Set ℂ)(m H c₀ k δ r₀ C Cr mOuter HOuter:ℝ) where
  B:FilledEnd Y K
  A:FilledEnd (F⁻¹'Y) (connectedComponentIn (F⁻¹'K) a)
  R:MarkedReturn A B F d
  J:NestedInclusion A B
  hKK:K⊆connectedComponentIn (F⁻¹'K) a
  b:ℂ
  j:Fin q
  hb:b∈connectedComponentIn (F⁻¹'K) a
  hbK:b∈K
  hFb:F b∈T j
  D₁:DiskCoordinates A.D (A.H b)
  D₂:DiskCoordinates B.D (B.H (F b))
  hPow:∀z∈ball (0:ℂ) 1,D₂.ψ (R.G (D₁.φ z))=z^d
  θ:Fin q→ℂ→ℂ
  P:Option (Fin q)→ℂ→ℂ
  h:Option (Fin q)→ℝ
  Sys:CanonicalIdeal.Sys (physicalDomain (ball (0:ℂ) 1) (fun j=>D₂.ψ '' (B.H '' T j)))
    (physicalF (ball (0:ℂ) 1) (fun j=>D₂.ψ '' (B.H '' T j))) P h
  hSize:∀j,D₂.ψ '' (B.H '' T j)⊆closedBall (0:ℂ) r₀∧δ≤Metric.diam (D₂.ψ '' (B.H '' T j))
  E:∀j,UniversalEnd (physicalDomain (ball (0:ℂ) 1) (fun j=>D₂.ψ '' (B.H '' T j)))
    (𝓝ˢ (D₂.ψ '' (B.H '' T j))) (θ j) (P (some j)) (h (some j))
  p:ℂ→ℂ
  hp:Univ (physicalDomain (ball (0:ℂ) 1) (fun j=>D₂.ψ '' (B.H '' T j))) p
  hp0:p 0=D₂.ψ (B.H a)
  Dyn:BushMiddleDynamics d (fun j=>D₂.ψ '' (B.H '' T j)) P h p (D₂.ψ∘J.G∘D₁.φ) (D₁.ψ (A.H a)) m H c₀ k
  M:∀j,BasedPetalMark (physicalDomain (ball (0:ℂ) 1) (fun j=>D₂.ψ '' (B.H '' T j)))
    (D₂.ψ '' (B.H '' Q j)) (D₂.ψ '' (B.H '' T j)) p (P (some j)) (h (some j))
  near:∀j,∃w∈S (h (some j)),w.im=h (some j)/2∧dd 0 ((M j).L.T' w)≤C
  cycle:ActualPetalCycleWitness (d:=d) (G:=Dyn.G) hq M
  hOuter:mOuter≤h none∧h none≤HOuter
  Θ:Fin q→ℝ
  hΘ:∀u,Θ u∈landingAngles d hd c a
  hCov:∀t∈landingAngles d hd c a,∃u,phaseAngle t=phaseAngle (Θ u)
  ring:RingCoordinates (ball (0:ℂ) 1) (D₂.ψ '' B.C)
  hRing:ring.h=B.h
  outerL:Fin q→ActualLiftedEnd p (P none) (h none)
  l:Fin q→ℂ→ℂ
  Λ:ℂ→ℂ
  hΛd:DifferentiableOn ℂ Λ (S ring.h)
  hΛm:MapsTo Λ (S ring.h) (S (h none))
  hΛp:∀z∈S ring.h,Λ (z+1)=Λ z-1
  hAcs:∀u,OuterAccessLift p ring.P ring.h (D₂.ψ∘B.H∘landedPhysicalRay hd c a (Θ u)) (l u)
  hEq:∀u,∀z∈S ring.h,l u z=(outerL u).T' (Λ z)
  hNear:∀u,∃w∈S ring.h,w.im=ring.h/2∧dd 0 (l u w)≤Cr

def ActualFullBushAxisData.outer {d q:ℕ}{hd:2≤d}{hq:2≤q}{c a:ℂ}{Y K:Set ℂ}{F:ℂ→ℂ}
    {T Q:Fin q→Set ℂ}{m H c₀ k δ r₀ C Cr mOuter HOuter:ℝ}
    (V:ActualFullBushAxisData hd hq c a Y K F T Q m H c₀ k δ r₀ C Cr mOuter HOuter):
    ActualNextOuterAxisData hd c a Y K T δ Cr mOuter HOuter :=
  ⟨V.B,V.B.H (F V.b),V.D₂,V.p,V.hp,V.hp0,fun j=>(V.hSize j).2,V.ring,V.hRing,V.P none,V.h none,V.hOuter,
    V.Θ,V.hΘ,V.hCov,V.outerL,V.l,V.Λ,V.hΛd,V.hΛm,V.hΛp,V.hAcs,V.hEq,V.hNear⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
