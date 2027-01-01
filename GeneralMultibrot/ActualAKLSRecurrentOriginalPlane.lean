/- Recurrent principal stop after ANY genuinely finite physical
mixed prefix. The actual normalized model comparison is transported
back through the last retained physical step (primitive or satellite)
with complete outer marked network and physical polynomial pullbacks.
At the genuine full-fill initial state literal identity models suffice. -/
module
public import GeneralMultibrot.ActualAKLSRecurrentBoundaryModelTransfer
public import GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
public import GeneralMultibrot.ActualAKLSRecurrentOriginalPlaneCore

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualMarkedMixedPhysicalTower
open GeneralMultibrot.ActualSharedRelativeMixedEntryMarked
open GeneralMultibrot.ActualStrongPairedSatelliteCensus GeneralMultibrot.ActualMarkedMixedDividingCensus
open GeneralMultibrot.ActualAKLSIdentityDividingCensus GeneralMultibrot.ActualAKLSRecurrentInitialMixedAdapter
open GeneralMultibrot.ActualAKLSRecurrentBoundaryModelTransfer
open GeneralMultibrot.ActualAKLSPrimitiveNetworkRigidityCore GeneralMultibrot.ActualAKLSSatelliteNetworkRigidityCore
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
namespace GeneralMultibrot.ActualAKLSRecurrentOriginalPlane
set_option maxHeartbeats 2000000
open GeneralMultibrot.ActualAKLSRecurrentOriginalPlaneCore GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed

theorem actual_recurrent_after_last_mixed_step {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b)(haB:a∈frontier (multibrotSet d))
    {A B:MixedState d hd a b}(hStep:MarkedMixedNext A B)
    (C:SharedRelativeCharts B.2)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hAQC:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hBQC:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hαInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hβInf:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (W:ℕ→PrincipalState C 1 1)(hNext:∀i,PrincipalNext (W i) (W (i+1)))
    (hGrowth:∀i,(W 0).1+2*i≤(W i).1):a=b:=by
  exact actual_recurrent_after_last_mixed_step_core hd
    (fun _ _ {_ _} ha hb P=>actual_phase_network_seed ha hb P) ha hb hCut haB hStep C
    hAQC hBQC hα hβ hαInf hβInf W hNext hGrowth

theorem actual_recurrent_principal_original_parameter_rigidity {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (haB:a∈frontier (multibrotSet d))(hbB:b∈frontier (multibrotSet d))
    (hCut:Indistinguishable d a b)
    (V:ℕ→MixedState d hd a b)(hV:(V 0).1=1)
    (hFillA:littleFill (V 0).2.base.left.L=filledJuliaSet d a)
    (hFillB:littleFill (V 0).2.base.right.L=filledJuliaSet d b)
    (m:ℕ)(hStep:∀i<m,DividingMixedNext (V i) (V (i+1)))
    (C:SharedRelativeCharts (V m).2)(hMain:MainIdentity (V m) C)
    (bA bB:NoWanderingDomains.BeltramiCoeff)(α β:ℂ)
    (hAQC:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hBQC:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    (hα:α≠0)(hβ:β≠0)
    (hαInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hβInf:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (T:PrincipalState C 1 1)(hEntry:EntryStage T)
    (hFailure:Nonempty (ModelSatelliteTestFailure C))
    (W:ℕ→PrincipalState C 1 1)(hW:W 0=T)(hNext:∀i,PrincipalNext (W i) (W (i+1)))
    (hGrowth:∀i,T.1+2*i≤(W i).1):a=b:=by
  exact actual_recurrent_principal_original_parameter_rigidity_core hd
    (fun _ _ {_ _} ha hb P=>actual_phase_network_seed ha hb P) ha hb haB hbB hCut V hV hFillA hFillB m hStep C hMain
    bA bB α β hAQC hBQC hα hβ hαInf hβInf T hEntry hFailure W hW hNext hGrowth

end GeneralMultibrot.ActualAKLSRecurrentOriginalPlane
