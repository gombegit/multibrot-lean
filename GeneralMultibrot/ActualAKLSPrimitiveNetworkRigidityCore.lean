/- Specialize the real full marked-cycle pullback rigidity endpoint
to the actual primitive network. Every critical-orbit point is in
the true finite little cycle and avoids the real periodic beta
anchors; the selected physical phases form one cyclic d-power orbit. -/
module
public import GeneralMultibrot.ActualAKLSPrimitivePhaseNetwork

public import GeneralMultibrot.ActualAKLSPhysicalModelQC

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualAKLSPrimitiveBetaPair GeneralMultibrot.ActualAKLSCyclePhaseGerms
open GeneralMultibrot.ActualAKLSPrimitivePhaseNetwork GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed
open GeneralMultibrot.ActualAKLSPhysicalModelQC GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualAKLSPrimitiveNetworkRigidityCore
set_option maxHeartbeats 4500000

/-- Exactly the generic finite physical network rigidity interface.
This core verifies the entire primitive branch independently of the
shared analytic network filling build; the final export supplies
this premise with the actual checked generic theorem. -/
def PhysicalNetworkRigidityForFinitePhases {d:ℕ}(hd:2≤d):Prop:=
  ∀{n:ℕ}{a b:ℂ},a∈RepellingInfinite d→b∈multibrotSet d→
    a∈frontier (multibrotSet d)→
    ∀P:PhaseNetwork (ι:=Fin n) (γ:=Fin n) d hd a b,
    (∀i,P.x (P.group i)≠0)→
    (∀j,criticalOrbit d a j∈⋃i,P.K i)→
    (∀i j,criticalOrbit d a j≠P.x (P.group i))→
    P.Q 0=0→P.Q a=b→
    (∀z∈⋃i,P.K i,criticalIter d b (P.Q z)=P.Q (criticalIter d a z))→
    ∀next:Fin n→Fin n,
    (∀i,MapsTo (criticalIter d a) (P.K i) (P.K (next i)))→
    (∀i,∀z∈P.K i,(fun w=>criticalIter d b (P.H i w))=ᶠ[𝓝 z]
      (fun w=>P.H (next i) (criticalIter d a w)))→
    (∀i,(phaseAngle (P.θ i))^d=phaseAngle (P.θ (next i)))→a=b


theorem actual_original_plane_rigidity_of_primitive_network_core {d n:ℕ}(hd:2≤d)(hRigid:PhysicalNetworkRigidityForFinitePhases hd)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈multibrotSet d)
    (haB:a∈frontier (multibrotSet d))
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(B:CommonPrimitiveBeta C)
    {H₀:ℂ→ℂ}(D:CyclePhaseGerms hd S.base.hn S.base.left S.base.right H₀)
    (N:PrimitivePhysicalNetworkData C B D):a=b:=by
  let P:=N.P
  let f:=criticalIter d a
  let g:=criticalIter d b
  let L:=S.base.left.L
  have hn:=S.base.hn
  have hPer(i:Fin n):orbitPoint d a (f^[i.val] B.x) n=f^[i.val] B.x:=by
    change f^[n] (f^[i.val] B.x)=f^[i.val] B.x
    have hFix:f^[n] B.x=B.x:=B.hxP.periodic.2
    rw [←iterate_add_apply,Nat.add_comm n i.val,iterate_add_apply,hFix]
  have hAvoid(i:Fin n)(j:ℕ):criticalOrbit d a j≠P.x (P.group i):=by
    change criticalOrbit d a j≠N.P.x (N.P.group i)
    rw [N.hGroup,id_eq,N.hX]
    exact critical_orbit_cannot_meet_preperiodic ha (m:=0) (n:=n) hn
      (by simpa [orbitPoint] using hPer i) j
  have hAnchor0(i:Fin n):P.x (P.group i)≠0:=by
    have h:=hAvoid i 0
    simpa only [criticalOrbit_zero] using h.symm
  have hOrbit(j:ℕ):criticalOrbit d a j∈⋃i:Fin n,P.K i:=by
    let i:Fin n:=⟨j%n,Nat.mod_lt _ hn⟩
    have e:=littleCycle_residue hn L S.base.left.h0 j
    have hz:criticalOrbit d a j∈P.K i:=by
      change criticalOrbit d a j∈N.P.K i
      rw [N.hK]
      exact e
    exact mem_iUnion.2 ⟨i,hz⟩
  have hQ0:P.Q 0=0:=by simpa only [criticalOrbit_zero] using N.hQorbit 0
  have hQa:P.Q a=b:=by simpa only [criticalOrbit_one_of_pos (by omega:0<d)] using N.hQorbit 1
  have hConj(z:ℂ)(hz:z∈⋃i:Fin n,P.K i):g (P.Q z)=P.Q (f z):=by
    obtain ⟨i,hzi⟩:=mem_iUnion.1 hz
    change z∈N.P.K i at hzi
    rw [N.hK] at hzi
    obtain ⟨w,hw,he⟩:=hzi
    exact (N.hQstep z (mem_littleCycle.2 ⟨i.val,i.isLt,w,hw,he⟩)).symm
  have hNext(i:Fin n):MapsTo f (P.K i) (P.K (nextPhase hn i)):=by
    change MapsTo f (N.P.K i) (N.P.K (nextPhase hn i))
    rw [N.hK,N.hK]
    exact D.hStepMem i
  have hStep(i:Fin n)(z:ℂ)(hz:z∈P.K i):
      (fun w=>g (P.H i w))=ᶠ[𝓝 z](fun w=>P.H (nextPhase hn i) (f w)):=by
    change z∈N.P.K i at hz
    rw [N.hK] at hz
    change (fun w=>g (N.P.H i w))=ᶠ[𝓝 z](fun w=>N.P.H (nextPhase hn i) (f w))
    rw [N.hH]
    exact D.hStep i z hz
  have hPhase(i:Fin n):(phaseAngle (P.θ i))^d=phaseAngle (P.θ (nextPhase hn i)):=by
    change (phaseAngle (N.P.θ i))^d=phaseAngle (N.P.θ (nextPhase hn i))
    rw [N.hθ,N.hθ,←pow_mul,←pow_succ]
    change (phaseAngle B.A)^(d^(i.val+1))=(phaseAngle B.A)^(d^((i.val+1)%n))
    by_cases h:i.val+1<n
    · rw [Nat.mod_eq_of_lt h]
    · have e:i.val+1=n:=by have := i.isLt;omega
      rw [e,Nat.mod_self,pow_zero,pow_one,B.hAP]
  exact hRigid ha hb haB P hAnchor0 hOrbit hAvoid
    hQ0 hQa hConj (nextPhase hn) hNext hStep hPhase

/-- Full original-parameter equality at a finite primitive last
return, once the true normalized terminal model comparison has
been lifted on the actual open return neighborhood. -/
theorem actual_original_plane_primitive_terminal_rigidity_core {d p s:ℕ}(hd:2≤d)(hs:2≤s)(hRigid:PhysicalNetworkRigidityForFinitePhases hd)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (haB:a∈frontier (multibrotSet d))
    {S:StrongPairedReturn d hd a b p}(C:SharedRelativeCharts S)
    (T:PrimitiveLiftData (s:=s) C)(N:SharedRelativeCharts T.new)(B:CommonPrimitiveBeta N)
    {H₀:ℂ→ℂ}{β₀:NoWanderingDomains.BeltramiCoeff}
    (hQC:NoWanderingDomains.IsQCAnalytic H₀ β₀)(hH0:H₀ 0=0)(hXY:H₀ B.x=B.y)
    (hImg:H₀ '' littleFill T.new.base.left.L=littleFill T.new.base.right.L)
    {U:Set ℂ}(hU:IsOpen U)(hKU:littleFill T.new.base.left.L⊆U)
    (hConj:∀z∈U,(criticalIter d b)^[p*s] (H₀ z)=H₀ ((criticalIter d a)^[p*s] z))
    (D:CyclePhaseGerms hd T.new.base.hn T.new.base.left T.new.base.right H₀):a=b:=by
  obtain ⟨P⟩:=actual_primitive_phase_network hd hs ha hb C T N B hQC hH0 hXY hImg hU hKU hConj D
  exact actual_original_plane_rigidity_of_primitive_network_core hd hRigid ha hb.1 haB N B D P

/-- Original parameter rigidity after a true final primitive step,
directly from the normalized terminal global QC comparison and the
verified all-depth physical phase rotation. All actual beta, full
phase network and postcritical germs are constructed internally. -/
theorem actual_original_plane_primitive_terminal_of_model_QC_core {d p s:ℕ}(hd:2≤d)(hs:2≤s)(hRigid:PhysicalNetworkRigidityForFinitePhases hd)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b)(haB:a∈frontier (multibrotSet d))
    {S:StrongPairedReturn d hd a b p}(C:SharedRelativeCharts S)
    (T:PrimitiveLiftData (s:=s) C)(N:SharedRelativeCharts T.new)(P:PhaseFamily N)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic N.Ca.J bA)
    (hQB:NoWanderingDomains.IsQCAnalytic N.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>N.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>N.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {M:ℂ→ℂ}{bM:NoWanderingDomains.BeltramiCoeff}
    (hM:NoWanderingDomains.IsQCAnalytic M bM)(hM0:M 0=0)
    (hMC:∀z:ℂ,M (criticalIter d N.Ca.a z)=criticalIter d N.Cb.a (M z))
    {ω:ℂ}(hRay:∀w:ℂ,‖w‖=1→∀t>0,
      M (rayPt (fun p=>globalChi d hd p.1 p.2) N.Ca.a w t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) N.Cb.a (ω*w) t)
    (hLabels:∀m w,w∈physicalFullPulledPhases T.new.base.left m N.x→P.Hb m w=ω*P.Ha m w):a=b:=by
  obtain ⟨B⟩:=actual_common_primitive_beta hd hs ha hb hCut C T N hQA.1.1
  obtain ⟨H₀,bH,hQC,hH0,hImg,hEq,⟨U,hU,hKU,hConj⟩,hMark⟩:=
    actual_physical_return_comparison_of_model_QC hd ha hb N P hQA hQB hM hM0 hMC hRay hLabels
  have hXY:=actual_common_primitive_beta_comparison hd ha hb N P B hQA.1.1 hQB.1.1 hα hβ hInf hInG
    hLabels hM.1.1.continuous hEq hRay
  obtain ⟨D⟩:=actual_cycle_phase_germs hd T.new.base.hn T.new.base.left T.new.base.right
    hQC hImg hU hKU hConj
  exact actual_original_plane_primitive_terminal_rigidity_core hd hs hRigid ha hb haB C T N B hQC hH0 hXY hImg hU hKU hConj D

end GeneralMultibrot.ActualAKLSPrimitiveNetworkRigidityCore
