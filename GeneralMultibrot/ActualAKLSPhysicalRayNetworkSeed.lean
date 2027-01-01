/- Actual compact marked ray/phase network, split into phase cores,
contact collars, and true positive-height exterior arcs joined at
one equipotential. The global filling is the verified finite local
network QC extension; all literal ray marks and physical phase
germs persist. -/
module
public import GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeedCore
public import GeneralMultibrot.ActualAKLSFiniteNetworkSeed
public import GeneralMultibrot.ActualAKLSContactBoundaryBundle
public import GeneralMultibrot.ActualAKLSPuncturedRaySeed
public import GeneralMultibrot.ActualNarrowGateDigit

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open TauCeti GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualAKLSFiniteNetworkSeed
open GeneralMultibrot.RigidityExteriorNormalization GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback GeneralMultibrot.ActualNarrowGateDigit
namespace GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
set_option maxHeartbeats 10000000

theorem actual_phase_network_seed {ι γ:Type*}[Fintype ι][Fintype γ]
    {d:ℕ}{hd:2≤d}{a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (P:PhaseNetwork (ι:=ι) (γ:=γ) d hd a b):
    ∃G:ℂ→ℂ,∃βG:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic G βG∧
      EqOn G P.Q (⋃i,P.K i)∧
      (∀i,∀z∈P.K i\{P.x (P.group i)},G=ᶠ[𝓝 z]P.H i)∧
      (∀i,∀t>0,G (actualRay d hd a (phaseAngle (P.θ i)) t)=actualRay d hd b (phaseAngle (P.θ i)) t)∧
      ExteriorMark d hd a b 2 G:=
  actual_phase_network_seed_core actual_finite_compact_network_seed ha hb P

end GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
