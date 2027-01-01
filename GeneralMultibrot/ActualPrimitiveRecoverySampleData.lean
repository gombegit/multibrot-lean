/- Literal actual recovered analytic sample, with source linkage and
physical normalized frame. This is data about the original
polynomial and carries no assumption of bounded critical orbit. -/
module
public import GeneralMultibrot.ActualPrimitiveRecoveryFrameBounds
public import GeneralMultibrot.ActualPrimitiveVirtualCoreLinkage
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveLinkedPaths
namespace GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample

def Disk:Set ℂ:=ball 0 1

/-- Literal original parameter return, with its true physical linked
source and uniform normalized frame. No assertion of boundedness of
the original critical orbit. -/
structure Sample (d p:ℕ)(c Z a:ℂ)(K:Set ℂ)(b B ρ r:ℝ) where
  source:AdmissibleSource d p c
  inverseComponent:source.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'source.V) 0
  linked:Linked d p c source.E a
  compact:IsCompact (closure source.E)
  strict:closure source.E⊆source.V
  full:IsPreconnected source.Vᶜ
  bounded:IsBounded source.V
  f:ℂ→ℂ
  g:ℂ→ℂ
  ω:ℂ
  phase:‖ω‖=1
  fDiff:DifferentiableOn ℂ f Disk
  fInj:InjOn f Disk
  fZero:f 0=0
  fLo:b≤‖deriv f 0‖
  fHi:‖deriv f 0‖≤B
  gDiff:DifferentiableOn ℂ g Disk
  gInj:InjOn g Disk
  gOne:g 0=1
  gLo:b≤‖deriv g 0‖
  gHi:‖deriv g 0‖≤B
  fPhysical:f ''Disk=(fun z:ℂ=>z/Z) ''source.E
  gPhysical:g ''Disk=(fun z:ℂ=>z/Z) ''source.V
  nest:f ''Disk⊆g ''closedBall 0 ρ
  core:K⊆f ''closedBall 0 r
  power:∀w∈Disk,((criticalIter d c)^[p]) (Z*f w)/Z=g (ω*w^d)

end GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample
