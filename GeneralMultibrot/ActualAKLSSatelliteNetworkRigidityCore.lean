/- Actual original-plane last-satellite terminal endpoint. The
normalized model comparison first calibrates both the older contact
and a genuine shared new-period noncontact mark. Then every physical
contact group and entire marked little cycle are sewn and pulled back. -/
module
public import GeneralMultibrot.ActualAKLSSatellitePhaseNetwork
public import GeneralMultibrot.ActualAKLSPhaseNetworkRigidityCore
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
open GeneralMultibrot.ActualAKLSPhysicalRayNetworkSeed GeneralMultibrot.ActualAKLSPhaseNetworkRigidityCore
open GeneralMultibrot.ActualAKLSContactModelAlignment GeneralMultibrot.ActualAKLSPhysicalModelQC
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
namespace GeneralMultibrot.ActualAKLSSatelliteNetworkRigidityCore
set_option maxHeartbeats 5500000

theorem actual_original_plane_rigidity_of_satellite_network_core {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (hSeed:PhaseNetworkSeedLaw (ι:=Fin (p*q)) (γ:=Fin p) hd)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈multibrotSet d)
    (haB:a∈frontier (multibrotSet d))
    (hx:ExactPeriodicPoint d a x p)
    (Ta:TrackedReturn d hd a (p*q))(Tb:TrackedReturn d hd b (p*q))
    {A:ℝ}(hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    {H:ℂ→ℂ}(D:CyclePhaseGerms hd (Nat.mul_pos hx.1 (by omega)) Ta Tb H)
    (N:SatellitePhysicalNetworkData Ta Tb x y A D):a=b:=by
  let P:=N.P
  let f:=criticalIter d a
  let g:=criticalIter d b
  let L:=Ta.L
  let n:=p*q
  have hn:0<n:=Nat.mul_pos hx.1 (by omega)
  have hPer(r:Fin p):orbitPoint d a (f^[r.val] x) p=f^[r.val] x:=by
    change f^[p] (f^[r.val] x)=f^[r.val] x
    have hFix:f^[p] x=x:=hx.periodic.2
    rw [←iterate_add_apply,Nat.add_comm p r.val,iterate_add_apply,hFix]
  have hAvoid(i:Fin n)(j:ℕ):criticalOrbit d a j≠P.x (P.group i):=by
    change criticalOrbit d a j≠N.P.x (N.P.group i)
    rw [N.hX]
    exact critical_orbit_cannot_meet_preperiodic ha (m:=0) (n:=p) hx.1
      (by simpa [orbitPoint] using hPer (P.group i)) j
  have hAnchor0(i:Fin n):P.x (P.group i)≠0:=by
    have h:=hAvoid i 0
    simpa only [criticalOrbit_zero] using h.symm
  have hOrbit(j:ℕ):criticalOrbit d a j∈⋃i:Fin n,P.K i:=by
    let i:Fin n:=⟨j%n,Nat.mod_lt _ hn⟩
    have e:=littleCycle_residue hn L Ta.h0 j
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
    change (phaseAngle A)^(d^(i.val+1))=(phaseAngle A)^(d^((i.val+1)%n))
    by_cases h:i.val+1<n
    · rw [Nat.mod_eq_of_lt h]
    · have e:i.val+1=n:=by have := i.isLt;omega
      rw [e,Nat.mod_self,pow_zero,pow_one,hAP]
  exact actual_original_plane_rigidity_of_phase_network_core ha hb haB hSeed P hAnchor0 hOrbit hAvoid
    hQ0 hQa hConj (nextPhase hn) hNext hStep hPhase

theorem actual_original_plane_satellite_terminal_of_model_QC_core {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (hSeed:PhaseNetworkSeedLaw (ι:=Fin (p*q)) (γ:=Fin p) hd)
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
  obtain ⟨H,bH,hH,hH0,hImg,hEq,⟨U,hU,hUK,hConj⟩,hMark⟩:=
    actual_physical_return_comparison_of_model_QC hd ha hb C P hQA hQB hM hM0 hMC hRay hLabels
  have hpn:p<p*q:=by have e:=Nat.mul_le_mul_left p hq;have := hx.1;omega
  have hxNe:x≠C.x:=by
    intro he
    rw [he] at hx
    exact hpn.ne (hx.2.symm.trans C.hxP.2)
  have hyNe:y≠C.y:=by
    intro he
    rw [he] at hy
    exact hpn.ne (hy.2.symm.trans C.hyP.2)
  have hxFix:(criticalIter d a)^[p*q] x=x:=by
    rw [iterate_mul]
    exact Function.iterate_fixed hx.periodic.2 q
  have hyFix:(criticalIter d b)^[p*q] y=y:=by
    rw [iterate_mul]
    exact Function.iterate_fixed hy.periodic.2 q
  obtain ⟨v,w,hv,hw,hVW,hVLand,hWLand⟩:=
    actual_contact_model_phase_rotation hd ha hb C P hQA.1.1 hQB.1.1 hα hβ hInf hInG hLabels
      hxK hyK hxFix hyFix hxNe hyNe (norm_phaseAngle A) hAP hA hB
  have hW':Tendsto (rayPt (fun z=>globalChi d hd z.1 z.2) C.Cb.a w) (𝓝[>]0) (𝓝 (M (C.Ca.J x))):=by
    refine (hM.1.1.continuous.continuousAt.tendsto.comp hVLand).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht':0<t:=ht
    rw [hVW]
    exact hRay _ hv t ht'
  have hXY:C.Cb.J y=M (C.Ca.J x):=tendsto_nhds_unique hWLand hW'
  have hHx:H x=y:=hQB.1.1.injective ((hEq x).trans hXY.symm)
  obtain ⟨u,hu,v,hv,huv⟩:=C.hTwo
  obtain ⟨T,hT⟩:=exists_real_angle hu.1
  have hUL: u∈actualLandedPhases d hd b C.y:=C.hΘ ▸ hu
  have hTA:T∈landingAngles d hd a C.x:=by
    change Tendsto (rayPt _ a (phaseAngle T)) _ _
    rw [hT];exact hu.2
  have hTB:T∈landingAngles d hd b C.y:=by
    change Tendsto (rayPt _ b (phaseAngle T)) _ _
    rw [hT];exact hUL.2
  have hUphase:u∈physicalFullPulledPhases S.base.left 0 C.x:=mem_iUnion₂.2
    ⟨u,hu,hu.1,by simp,C.x,C.hxK,by simp,hu.2⟩
  obtain ⟨z,hz,hza,hzb⟩:=hMark 0 u hUphase
  have hZX:z=C.x:=tendsto_nhds_unique hza hu.2
  have hZY:H z=C.y:=tendsto_nhds_unique hzb hUL.2
  have hHZW:H C.x=C.y:=hZX ▸ hZY
  obtain ⟨D⟩:=actual_cycle_phase_germs hd S.base.hn S.base.left S.base.right hH hImg hU hUK hConj
  obtain ⟨N⟩:=actual_satellite_phase_network hd hq ha hb hCut hx hy Pa Pb S.base.left S.base.right
    hNestA hNestB hxK hyK hA hB hAP hAM hH hH0 hHx hImg (fun v hv=>hConj v (hUK hv))
    C.hxP C.hyP C.hxK C.hyK hHZW hTA hTB D
  exact actual_original_plane_rigidity_of_satellite_network_core hd hq hSeed ha hb.1 haB hx S.base.left S.base.right hAP D N

end GeneralMultibrot.ActualAKLSSatelliteNetworkRigidityCore
