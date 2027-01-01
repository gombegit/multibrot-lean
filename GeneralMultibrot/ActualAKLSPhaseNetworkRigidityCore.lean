/- Final original-plane application of the actual compact ray
network seed. Pointwise cycle conjugacy is retained on the entire
filled-cycle carrier, while genuine first-step phase germs are
required only along the nonperiodic postcritical orbit. -/
module
public import GeneralMultibrot.ActualAKLSPhaseNetworkData
public import GeneralMultibrot.ActualAKLSMarkedCyclePullbackRigidity

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualAKLSMarkedCyclePullbackRigidity
namespace GeneralMultibrot.ActualAKLSPhaseNetworkRigidityCore
set_option maxHeartbeats 5000000

def PhaseNetworkSeedLaw {ι γ:Type*}[Fintype ι][Fintype γ] {d:ℕ}(hd:2≤d):Prop:=
  ∀{a b:ℂ},a∈multibrotSet d→b∈multibrotSet d→
    ∀P:PhaseNetwork (ι:=ι) (γ:=γ) d hd a b,
    ∃G:ℂ→ℂ,∃βG:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic G βG∧
      EqOn G P.Q (⋃i,P.K i)∧
      (∀i,∀z∈P.K i\{P.x (P.group i)},G=ᶠ[𝓝 z]P.H i)∧
      (∀i,∀t>0,G (actualRay d hd a (phaseAngle (P.θ i)) t)=actualRay d hd b (phaseAngle (P.θ i)) t)∧
      ExteriorMark d hd a b 2 G

theorem actual_original_plane_rigidity_of_phase_network_core {ι γ:Type*}[Fintype ι][Fintype γ]
    {d:ℕ}{hd:2≤d}{a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈multibrotSet d)
    (haB:a∈frontier (multibrotSet d))
    (hSeed:PhaseNetworkSeedLaw (ι:=ι) (γ:=γ) hd)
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
  let f:=criticalIter d a
  let g:=criticalIter d b
  let K:=⋃i,P.K i
  obtain ⟨G,β,hG,hGQ,hGphase,hRay,hExt⟩:=hSeed ha.1 hb P
  have hMap:MapsTo f K K:=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨next i,hNext i hi⟩
  have hConj:∀z∈K,g (G z)=G (f z):=by
    intro z hz
    rw [hGQ hz,hGQ (hMap hz)]
    exact hQConj z hz
  let Θ:=range (fun i=>phaseAngle (P.θ i))
  have hPow:∀v∈Θ,v^d∈Θ:=by
    rintro _ ⟨i,rfl⟩
    exact ⟨next i,(hPhase i).symm⟩
  have hGX(i:ι):G (P.x (P.group i))=P.y (P.group i):=
    (hGQ (mem_iUnion.2 ⟨i,P.hx i⟩)).trans (P.hQx i)
  have hPost(j:ℕ):(fun z=>g (G z))=ᶠ[𝓝 (criticalOrbit d a j)](fun z=>G (f z)):=by
    obtain ⟨i,hi⟩:=mem_iUnion.1 (hOrbit j)
    let z:=criticalOrbit d a j
    have hz:z∈P.K i\{P.x (P.group i)}:=⟨hi,hNot i j⟩
    have hIter:criticalOrbit d a (j+1)=f z:=criticalOrbit_succ d a j
    have hz':f z∈P.K (next i)\{P.x (P.group (next i))}:=
      ⟨hNext i hi,hIter ▸ hNot (next i) (j+1)⟩
    have hA:=hGphase i z hz
    have hB:=hGphase (next i) (f z) hz'
    have hT:Tendsto f (𝓝 z) (𝓝 (f z)):=(show Continuous f by exact continuous_pow d |>.add continuous_const).continuousAt.tendsto
    filter_upwards [hA,hB.comp_tendsto hT,hStep i z hi] with w hw₁ hw₂ hw₃
    change g (G w)=G (f w)
    change G (f w)=P.H (next i) (f w) at hw₂
    rw [hw₁,hw₂]
    exact hw₃
  have hG0:G 0=0:=(hGQ (by simpa [criticalOrbit] using hOrbit 0)).trans hQ0
  have hGa:G a=b:=(hGQ (by simpa [criticalOrbit_one_of_pos (by omega:0<d)] using hOrbit 1)).trans hQa
  exact actual_original_boundary_rigidity_of_full_marked_cycle hd ha hb haB P.K
    (fun i=>P.x (P.group i)) (fun i=>phaseAngle (P.θ i)) P.hK (fun i=>(P.hConn i).isPreconnected)
    P.hx hAnchor0 hOrbit hMap
    (by rintro _ ⟨i,rfl⟩;exact norm_phaseAngle _) hPow (fun i=>mem_range_self i)
    hG hG0 hGa P.hLand (fun i=>hGX i ▸ P.hLand' i)
    (by rintro _ ⟨i,rfl⟩;exact hRay i) hConj hPost (by norm_num:0<(2:ℝ)) hExt

end GeneralMultibrot.ActualAKLSPhaseNetworkRigidityCore
