/- A finite atlas of strict physical-chart neighborhoods, obtained from
every ultrafilter of genuine original boundary samples. This is a
first atlas of normalized actual returns, not yet the common scalar
class-zero atlas of the local diameter theorem. -/
module
public import GeneralMultibrot.ActualPrimitiveRegularBoundaryAtlasFrameRoom
public import GeneralMultibrot.ActualPrimitiveOriginalFrameStrictChart
public import GeneralMultibrot.ActualPrimitiveUniformNarrowChartBarrier
public import GeneralMultibrot.ActualPrimitiveUltrafilterLocalAtlas
public import GeneralMultibrot.ActualPrimitiveBoundaryCopyFrameUniformRoomChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveGeneralFilterFrameConvergence
open GeneralMultibrot.ActualPrimitiveRegularBoundaryAtlasFrameRoom
open GeneralMultibrot.ActualPrimitiveOriginalFrameStrictChart
open GeneralMultibrot.ActualPrimitiveUniformNarrowChartBarrier
open GeneralMultibrot.ActualPrimitiveUltrafilterLocalAtlas
open GeneralMultibrot.ActualPrimitiveBoundaryCopyFrameUniformRoomChart
open GeneralMultibrot.ActualPrimitiveCopyFixedModelRoomLaw
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveUniformFixedModelRoomRecovery
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
namespace GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
set_option maxHeartbeats 5000000

structure CopyCorridorRoomChart (d:ℕ)(hd:2≤d) where
  G:ℂ→ℂ
  frame:Frame d G
  a:ℂ
  connectedLabel:a∈multibrotSet d
  nonzeroLabel:a≠0
  J:ℂ≃ₜℂ
  β:BeltramiCoeff
  qc:IsQCAnalytic J β
  zero:J 0=0
  map:J ''fill frame=filledJuliaSet d a
  O:Set ℂ
  Oopen:IsOpen O
  core:fill frame⊆O
  sub:O⊆frame.U
  conj:∀z∈O,J (G z)=criticalIter d a (J z)
  hol:∀ᵐ z:ℂ,z∈fill frame→DifferentiableAt ℂ J z
  K:Set ℂ
  N:Set ℂ
  scale:G 0≠0
  compact:IsCompact K
  connected:IsPreconnected K
  full:IsPreconnected Kᶜ
  nontrivial:K.Nontrivial
  Kzero:(0:ℂ)∈K
  Kone:(1:ℂ)∈K
  scaled:(fun z:ℂ=>G 0*z) ''K=fill frame
  Nopen:IsOpen N
  Ncore:fill frame⊆N
  Nsub:N⊆O
  δ:ℝ
  b:ℝ
  B:ℝ
  ρ:ℝ
  r:ℝ
  C:ℝ
  δpos:0<δ
  Cpos:0<C
  bpos:0<b
  Bpos:0<B
  ρlt:ρ<1
  rlt:r<1
  room:CopyUniformRoomLaw d hd K δ b B ρ r C
  model:ModelChart G ((fun z:ℂ=>G 0*z) ''K) N
  Up:Set ℂ
  Upopen:IsOpen Up
  Upconn:IsPreconnected Up
  Upcompact:IsCompact (closure Up)
  Upsub:closure Up⊆N
  Wsub:closure model.W⊆Up
  Qsub:closure model.Q⊆N
  cap:ℝ
  capPos:0<cap
  capBound:∀z∈closure Up,‖G z‖≤cap/4
  capRoom:‖G 0‖*(C*Metric.diam K)<cap/2
  fitUp:MapsTo (fun z:ℂ=>z/G 0) (closure Up) (thickening (δ*Metric.diam K) K)
  fitQ:MapsTo (fun z:ℂ=>z/G 0) (closure model.Q) (thickening (δ*Metric.diam K) K)
  fitW:MapsTo (fun z:ℂ=>z/G 0) (closure model.W) (thickening (δ*Metric.diam K) K)
  q:ℕ→ℂ
  m:ℕ
  qUp:∀i,q i∈Up
  qNonzero:∀i,q i≠0
  qLim:Tendsto q atTop (𝓝 0)
  barrier:∀(n:ℕ)(hn:3≤n+1)(σ a c:ℂ),
    Nonempty (PrimitiveCopyMember (p:=n+1) hd a)→
    c∈frontier (model.openClass d (n+1) (coeffScale d n σ) cap Up a)→
    ∃k<m+1,1/((m:ℝ)+1)≤‖actualReturn d n σ c (q k)-G (q k)‖

end GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
