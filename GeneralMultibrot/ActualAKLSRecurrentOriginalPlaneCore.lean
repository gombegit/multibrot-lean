/- Recurrent principal stop after ANY genuinely finite physical
mixed prefix. The actual normalized model comparison is transported
back through the last retained physical step (primitive or satellite)
with complete outer marked network and physical polynomial pullbacks.
At the genuine full-fill initial state literal identity models suffice. -/
module
public import GeneralMultibrot.ActualAKLSRecurrentBoundaryModelTransfer
public import GeneralMultibrot.ActualAKLSPrimitiveNetworkRigidityCore
public import GeneralMultibrot.ActualAKLSSatelliteNetworkRigidityCore
public import GeneralMultibrot.ActualAKLSIdentityDividingCensus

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
open GeneralMultibrot.ActualAKLSPhaseNetworkRigidityCore
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
namespace GeneralMultibrot.ActualAKLSRecurrentOriginalPlaneCore
set_option maxHeartbeats 6500000

theorem actual_recurrent_after_last_mixed_step_core {d:ℕ}(hd:2≤d)
    (hSeed:∀n p:ℕ,PhaseNetworkSeedLaw (ι:=Fin n) (γ:=Fin p) hd)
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
  obtain ⟨P,ζ,hζN,hζ,hLabels,M,bM,hM,hM0,hMC,hRay⟩:=
    actual_recurrent_boundary_model_QC hd ha hb hCut haB C hAQC hBQC hα hβ hαInf hβInf W hNext hGrowth
  rcases hStep.2 with hPrim|hSat
  · obtain ⟨s,hs,C₀,T,hB,_⟩:=hPrim
    subst B
    have hRigid:PhysicalNetworkRigidityForFinitePhases hd:=by
      intro n a b ha hb haB P hAnchor0 hOrbit hNot hQ0 hQa hQConj next hNext hStep hPhase
      exact actual_original_plane_rigidity_of_phase_network_core ha hb haB (hSeed n n) P hAnchor0 hOrbit hNot hQ0 hQa hQConj next hNext hStep hPhase
    exact actual_original_plane_primitive_terminal_of_model_QC_core hd hs hRigid ha hb hCut haB C₀ T C P
      hAQC hBQC hα hβ hαInf hβInf hM hM0 hMC hRay hLabels
  · obtain ⟨q,hq,hPer,hNestA,hNestB,x,hxK,y,hyK,hx,hy,θ,φ,hG,hG',hB1,hAP,hAM,hCritA,hCritB,hOppA,hOppB⟩:=hSat
    rcases B with ⟨n,S⟩
    change n=A.1*q at hPer
    subst n
    exact actual_original_plane_satellite_terminal_of_model_QC_core hd hq (hSeed (A.1*q) A.1) ha hb hCut haB hx hy
      A.2.base.left A.2.base.right C P hNestA hNestB hxK hyK hG.1 hG'.1 hAP hAM
      hAQC hBQC hα hβ hαInf hβInf hM hM0 hMC hRay hLabels

/-- Exact endpoint in the actual initial-identity normalized global
census. The two finite-prefix cases use genuine generating steps,
not labels of a chosen abstract model or any tuning homeomorphism. -/
theorem actual_recurrent_principal_original_parameter_rigidity_core {d:ℕ}(hd:2≤d)
    (hSeed:∀n p:ℕ,PhaseNetworkSeedLaw (ι:=Fin n) (γ:=Fin p) hd)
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
  rw [←hW] at hGrowth
  cases m with
  | zero=>
    exact actual_recurrent_initial_mixed_state_parameter_rigidity hd ha hb hCut haB (V 0) hV hFillA hFillB
      C hMain hAQC hBQC hα hβ hαInf hβInf W hNext hGrowth
  | succ m=>
    exact actual_recurrent_after_last_mixed_step_core hd hSeed ha hb hCut haB (hStep m (Nat.lt_succ_self m)).1
      C hAQC hBQC hα hβ hαInf hβInf W hNext hGrowth

end GeneralMultibrot.ActualAKLSRecurrentOriginalPlaneCore
