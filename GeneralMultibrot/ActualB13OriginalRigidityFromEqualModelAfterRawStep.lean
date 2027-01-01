/-  Close the original-plane implication after normalized
model equality at a genuine successful satellite raw step.
The actual previous/current tracked returns and actual common
raw characteristic pair supply the complete physical cycle
network. The central satellite terminal consumer already
constructs and sews that network, and pulls it back, so no
external landing, host containment, MLC or class substitution
is added here. -/
module
public import GeneralMultibrot.ActualAKLSSatelliteNetworkRigidity
public import GeneralMultibrot.ActualStrongPairedSatelliteCensus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualAKLSSatelliteNetworkRigidity GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5200000

theorem actual_original_rigidity_from_equal_models_after_raw_step {d p n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b)(haB:a∈frontier (multibrotSet d))
    (Prev:StrongPairedReturn d hd a b p)(S:StrongPairedReturn d hd a b n)
    (hStep:ActualSatelliteStep hd (⟨p,Prev⟩:PairState d hd a b) ⟨n,S⟩)
    (C:SharedRelativeCharts S)(P:PhaseFamily C)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hQB:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (hAligned:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Ha m w=P.Hb m w)
    (hEq:C.Ca.a=C.Cb.a):a=b:=by
  obtain ⟨q,hq,hn,hNestA,hNestB,x,hxK,y,hyK,hx,hy,A,B,hA,hB,hB1,hAP,hAM,_,_,_,_⟩:=hStep
  change n=p*q at hn
  subst n
  obtain ⟨bI,hI⟩:=qc_affine (a:=1) one_ne_zero 0
  have hM:NoWanderingDomains.IsQCAnalytic (id:ℂ→ℂ) bI:=by
    change NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>z) bI
    simpa using hI
  have hMC:∀z:ℂ,id (criticalIter d C.Ca.a z)=criticalIter d C.Cb.a (id z):=by
    intro z;simpa only[id_eq,hEq]
  have hRay:∀w:ℂ,‖w‖=1→∀t>0,
      id (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a w t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a ((1:ℂ)*w) t:=by
    intro w hw t ht
    simp only[id_eq,hEq,one_mul]
  exact actual_original_plane_satellite_terminal_of_model_QC hd hq ha hb hCut haB hx hy
    Prev.base.left Prev.base.right C P hNestA hNestB hxK hyK hA.1 hB.1 hAP hAM
    hQA hQB hα hβ hInf hInG hM rfl hMC hRay
    (fun m w hw=>by simpa only[one_mul] using (hAligned m w hw).symm)

/-- Literal consumer at the actual selected tail index. Neither
the predecessor nor the current return is reselected. -/
theorem actual_original_rigidity_from_equal_models_in_raw_tower {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b)(haB:a∈frontier (multibrotSet d))
    (s:ℕ→PairState d hd a b)(hs:∀j,ActualSatelliteStep hd (s j) (s (j+1)))
    (j:ℕ)(C:SharedRelativeCharts (s (j+1)).2)(P:PhaseFamily C)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hQB:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (hAligned:∀m w,w∈physicalFullPulledPhases (s (j+1)).2.base.left m C.x→P.Ha m w=P.Hb m w)
    (hEq:C.Ca.a=C.Cb.a):a=b:=
  actual_original_rigidity_from_equal_models_after_raw_step hd ha hb hCut haB
    (s j).2 (s (j+1)).2 (hs j) C P hQA hQB hα hβ hInf hInG hAligned hEq

end GeneralMultibrot.ActualNormalizedFilledEnd
