/- Actual original-plane last-satellite terminal endpoint. The
normalized model comparison first calibrates both the older contact
and a genuine shared new-period noncontact mark. Then every physical
contact group and entire marked little cycle are sewn and pulled back. -/
module
public import GeneralMultibrot.ActualAKLSSatelliteNetworkRigidityCore
public import GeneralMultibrot.ActualAKLSPhaseNetworkRigidity
public import GeneralMultibrot.ActualAKLSContactModelAlignment

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualAKLSSharedNormalizedCharts GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualAKLSCyclePhaseGerms GeneralMultibrot.ActualAKLSSatellitePhaseNetwork
open GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed GeneralMultibrot.ActualAKLSPhaseNetworkRigidity
open GeneralMultibrot.ActualAKLSContactModelAlignment GeneralMultibrot.ActualAKLSPhysicalModelQC
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
namespace GeneralMultibrot.ActualAKLSSatelliteNetworkRigidity
set_option maxHeartbeats 2000000
open GeneralMultibrot.ActualAKLSSatelliteNetworkRigidityCore

theorem actual_original_plane_rigidity_of_satellite_network {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈multibrotSet d)
    (haB:a∈frontier (multibrotSet d))
    (hx:ExactPeriodicPoint d a x p)
    (Ta:TrackedReturn d hd a (p*q))(Tb:TrackedReturn d hd b (p*q))
    {A:ℝ}(hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    {H:ℂ→ℂ}(D:CyclePhaseGerms hd (Nat.mul_pos hx.1 (by omega)) Ta Tb H)
    (N:SatellitePhysicalNetworkData Ta Tb x y A D):a=b:=by
  exact actual_original_plane_rigidity_of_satellite_network_core hd hq
    (fun {_ _} ha hb P=>actual_phase_network_seed ha hb P) ha hb haB hx Ta Tb hAP D N

theorem actual_original_plane_satellite_terminal_of_model_QC {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b)(haB:a∈frontier (multibrotSet d))
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (Pa:TrackedReturn d hd a p)(Pb:TrackedReturn d hd b p)
    {S:StrongPairedReturn d hd a b (p*q)}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hNestA:littleFill S.base.left.L⊆littleFill Pa.L)
    (hNestB:littleFill S.base.right.L⊆littleFill Pb.L)
    (hxK:x∈littleFill S.base.left.L)(hyK:y∈littleFill S.base.right.L)
    {A:ℝ}(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hQB:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {M:ℂ→ℂ}{bM:NoWanderingDomains.BeltramiCoeff}
    (hM:NoWanderingDomains.IsQCAnalytic M bM)(hM0:M 0=0)
    (hMC:∀z:ℂ,M (criticalIter d C.Ca.a z)=criticalIter d C.Cb.a (M z))
    {ω:ℂ}(hRay:∀w:ℂ,‖w‖=1→∀t>0,
      M (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a w t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (ω*w) t)
    (hLabels:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Hb m w=ω*P.Ha m w):a=b:=by
  exact actual_original_plane_satellite_terminal_of_model_QC_core hd hq
    (fun {_ _} ha hb P=>actual_phase_network_seed ha hb P) ha hb hCut haB hx hy Pa Pb C P
    hNestA hNestB hxK hyK hA hB hAP hAM hQA hQB hα hβ hInf hInG hM hM0 hMC hRay hLabels

end GeneralMultibrot.ActualAKLSSatelliteNetworkRigidity
