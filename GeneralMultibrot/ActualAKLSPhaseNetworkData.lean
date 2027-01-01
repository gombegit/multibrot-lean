/- Common exact physical ray-network data, separated from the substantial
global analytic QC filling proof so independent primitive and satellite
constructors can be checked in parallel. Public namespace unchanged. -/
module
public import GeneralMultibrot.ActualAKLSContactGapAssignment
public import GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
public import GeneralMultibrot.ActualRayReturnOrder

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
namespace GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed

def canon (d:ℕ)(hd:2≤d)(a b:ℂ)(z:ℂ):ℂ:=
  globalChi d hd b (globalPhi d hd a z)

structure PhaseNetwork {ι γ:Type*}(d:ℕ)(hd:2≤d)(a b:ℂ) where
  K : ι→Set ℂ
  hK : ∀i,IsCompact (K i)
  hConn : ∀i,IsConnected (K i)
  hFilled : ∀i,K i⊆filledJuliaSet d a
  group : ι→γ
  x : γ→ℂ
  y : γ→ℂ
  hxInj : Injective x
  hx : ∀i,x (group i)∈K i
  hMeet : ∀i j,i≠j→K i∩K j⊆{x (group i)}
  Q : ℂ→ℂ
  hQinj : InjOn Q (⋃i,K i)
  hQfill : MapsTo Q (⋃i,K i) (filledJuliaSet d b)
  hQx : ∀i,Q (x (group i))=y (group i)
  H : ι→ℂ→ℂ
  βH : ι→NoWanderingDomains.BeltramiCoeff
  hH : ∀i,NoWanderingDomains.IsQCAnalytic (H i) (βH i)
  hHQ : ∀i,EqOn (H i) Q (K i)
  C : γ→ℂ→ℂ
  βC : γ→NoWanderingDomains.BeltramiCoeff
  hC : ∀j,NoWanderingDomains.IsQCAnalytic (C j) (βC j)
  hCx : ∀j,C j (x j)=y j
  hPatch : ∀i,∃δ>0,∀z∈(K i\{x (group i)})∩ball (x (group i)) δ,
    C (group i)=ᶠ[𝓝 z]H i
  θ : ι→ℝ
  hLand : ∀i,θ i∈landingAngles d hd a (x (group i))
  hLand' : ∀i,θ i∈landingAngles d hd b (y (group i))
  hRay : ∀i,∃s>0,∀t∈Ioo 0 s,
    C (group i) (actualRay d hd a (phaseAngle (θ i)) t)=actualRay d hd b (phaseAngle (θ i)) t∧
    C (group i)=ᶠ[𝓝 (actualRay d hd a (phaseAngle (θ i)) t)]canon d hd a b

end GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
