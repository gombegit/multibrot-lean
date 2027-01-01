/- Final original-plane application of the actual compact ray
network seed. Pointwise cycle conjugacy is retained on the entire
filled-cycle carrier, while genuine first-step phase germs are
required only along the nonperiodic postcritical orbit. -/
module
public import GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
public import GeneralMultibrot.ActualAKLSPhaseNetworkRigidityCore

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualAKLSMarkedCyclePullbackRigidity
namespace GeneralMultibrot.ActualAKLSPhaseNetworkRigidity
set_option maxHeartbeats 2000000
open GeneralMultibrot.ActualAKLSPhaseNetworkRigidityCore

theorem actual_original_plane_rigidity_of_phase_network {ι γ:Type*}[Fintype ι][Fintype γ]
    {d:ℕ}{hd:2≤d}{a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈multibrotSet d)
    (haB:a∈frontier (multibrotSet d))
    (P:PhaseNetwork (ι:=ι) (γ:=γ) d hd a b)
    (hAnchor0:∀i,P.x (P.group i)≠0)
    (hOrbit:∀j,criticalOrbit d a j∈⋃i,P.K i)
    (hNot:∀i j,criticalOrbit d a j≠P.x (P.group i))
    (hQ0:P.Q 0=0)(hQa:P.Q a=b)
    (hQConj:∀z∈⋃i,P.K i,criticalIter d b (P.Q z)=P.Q (criticalIter d a z))
    (next:ι→ι)
    (hNext:∀i,MapsTo (criticalIter d a) (P.K i) (P.K (next i)))
    (hStep:∀i,∀z∈P.K i,(fun w=>criticalIter d b (P.H i w))=ᶠ[𝓝 z]
      (fun w=>P.H (next i) (criticalIter d a w)))
    (hPhase:∀i,(phaseAngle (P.θ i))^d=phaseAngle (P.θ (next i))):
    a=b:=by
  exact actual_original_plane_rigidity_of_phase_network_core ha hb haB
    (fun {_ _} ha hb P=>actual_phase_network_seed ha hb P) P hAnchor0 hOrbit hNot hQ0 hQa
    hQConj next hNext hStep hPhase

end GeneralMultibrot.ActualAKLSPhaseNetworkRigidity
