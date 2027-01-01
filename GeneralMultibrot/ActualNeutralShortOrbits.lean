/- At a primitive parabolic root, all short neutral dynamical phases
belong to at most two complete angular orbits, one containing the
actual landed parameter phase. Satellite roots have exactly one such
orbit by the already verified neutral characteristic theorem. -/
module
public import GeneralMultibrot.ActualNeutralPrimitivePortrait
public import GeneralMultibrot.UnboundedActualNamedNeutralOrbit
public import GeneralMultibrot.ParabolicParameterPhaseExact
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.UnboundedActualNamedNeutralOrbit GeneralMultibrot.ActualNeutralPrimitivePortrait
open GeneralMultibrot.ActualPrimitivePortraitTwoPhases GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ParabolicParameterPhaseExact
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualPeriodicParameterLanding
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualNeutralShortOrbits
set_option maxHeartbeats 2200000

def phaseOrbit (d n:ℕ)(u:ℂ):Set ℂ:={v|∃i < n,v=u^(d^i)}

def neutralShortPhases (d:ℕ)(hd:2 ≤ d)(r:ℂ)(n:ℕ):Set ℂ:=
  {u|‖u‖=1∧u^(d^n)=u∧∃z:ℂ,PeriodicPointOfPeriod d r z n∧
    ‖cycleMultiplier d r z n‖=1∧Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) r u) (𝓝[>]0) (𝓝 z)}

theorem phaseOrbit_shift {d n:ℕ}{u v w:ℂ}(hp:u^(d^n)=u)
    (hv:v∈phaseOrbit d n u)(hw:w∈phaseOrbit d n u):
    ∃k:ℕ,w=v^(d^k):=by
  obtain ⟨i,hi,rfl⟩:=hv
  obtain ⟨j,hj,rfl⟩:=hw
  refine ⟨n-i+j,?_⟩
  rw [←pow_mul,←pow_add,show i+(n-i+j)=n+j by omega,pow_add,pow_mul,hp]

theorem phaseOrbit_cycle_disjoint {d n p:ℕ}(hd:2 ≤ d){c x y u v w:ℂ}
    (hc:c∈multibrotSet d)(hu:‖u‖=1)(hp:u^(d^n)=u)
    (hv:v∈phaseOrbit d n u)(hw:w∈phaseOrbit d n u)
    (hV:Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 x))
    (hW:Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>]0) (𝓝 y))
    (hx:PeriodicPointOfPeriod d c x p):
    ∃i < p,y=orbitPoint d c x i:=by
  obtain ⟨k,hk⟩:=phaseOrbit_shift hp hv hw
  have hVN:‖v‖=1:=by obtain ⟨j,hj,rfl⟩:=hv;simp [norm_pow,hu]
  have h:=image_ray_lands hd (globalChart d hd) hc hVN k hV
  rw [←hk] at h
  refine ⟨k%p,Nat.mod_lt _ hx.1,?_⟩
  rw [←orbitPoint_mod_period hx]
  exact tendsto_nhds_unique hW h

theorem phaseOrbit_same_landing_unique {d n:ℕ}(hd:2 ≤ d){c x u v w:ℂ}
    (hc:c∈multibrotSet d)(hu:‖u‖=1)(hp:u^(d^n)=u)
    (hv:v∈phaseOrbit d n u)(hw:w∈phaseOrbit d n u)
    (hV:Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 x))
    (hW:Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>]0) (𝓝 x))
    (hx:ExactPeriodicPoint d c x n):w=v:=by
  obtain ⟨k,hk⟩:=phaseOrbit_shift hp hv hw
  have hVN:‖v‖=1:=by obtain ⟨j,hj,rfl⟩:=hv;simp [norm_pow,hu]
  have h:=image_ray_lands hd (globalChart d hd) hc hVN k hV
  rw [←hk] at h
  have hFix:orbitPoint d c x k=x:=tendsto_nhds_unique h hW
  have hD:n∣k:=by
    have hE:= (show IsPeriodicPt (criticalIter d c) k x from hFix).minimalPeriod_dvd
    rwa [hx.2] at hE
  obtain ⟨j,rfl⟩:=hD
  have hvPer:v^(d^n)=v:=by
    obtain ⟨i,hi,rfl⟩:=hv
    rw [←pow_mul,←pow_add,Nat.add_comm,pow_add,pow_mul,hp]
  have hvM:IsPeriodicPt (fun z:ℂ=>z^d) n v:=by
    change (fun z:ℂ=>z^d)^[n] v=v
    rw [iterate_phase_power,hvPer]
  have hM:=hvM.mul_const j
  change (fun z:ℂ=>z^d)^[n*j] v=v at hM
  rw [iterate_phase_power] at hM
  exact hk.trans hM

theorem actual_primitive_short_neutral_two_orbits {d p:ℕ}(hd:2 ≤ d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {r b:ℂ}(hb:ExactPeriodicPoint d r b p)(hμ:cycleMultiplier d r b p=1)
    {A:ℝ}(hAL:PeriodicLanded E r (phaseAngle A)):
    ∃B:ℂ,‖B‖=1∧B^(d^p)=B∧neutralShortPhases d hd r p⊆phaseOrbit d p (phaseAngle A)∪phaseOrbit d p B:=by
  have hr:r∈multibrotSet d:=ray_landing_mem hd E (norm_phaseAngle A) hAL.2.2
  have hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) 1:=by rw [hμ];exact IsPrimitiveRoot.one
  have hAP:(phaseAngle A)^(d^p)=phaseAngle A:=by
    simpa using (parabolic_parameter_landed_phase_exact_period hd one_pos E hE hb hPrim hAL).1
  have hAM(j:ℕ)(hj:0 < j)(he:(phaseAngle A)^(d^j)=phaseAngle A):p ≤ j:=by
    exact Nat.le_of_dvd hj (by simpa using (parabolic_parameter_landed_phase_exact_period hd one_pos E hE hb hPrim hAL).2 j hj he)
  have hCl:r∈closure (phaseParameters d (fun t=>globalPhi d hd t.1 t.2) (phaseAngle A)):=by
    apply mem_closure_of_tendsto hAL.2.2
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_parameter_ray_in_phase hd E hE (norm_phaseAngle A) ht
  obtain ⟨z,hZ,hZμ,hZA⟩:=periodic_phase_cluster_has_indifferent_landing hd hr (norm_phaseAngle A) hb.1 hAP hCl
  obtain ⟨i,hi⟩:=neutral_periodic_point_same_orbit hd hb (by rw [hμ,norm_one]) hZ hZμ.le
  have hzExact:ExactPeriodicPoint d r z p:=hi ▸ exact_periodic_shift hb i
  have hzμ:cycleMultiplier d r z p=1:=by rw [←hi,cycleMultiplier_periodic_shift hb.periodic,hμ]
  have hZA':phaseAngle A∈actualLandedPhases d hd r z:=⟨norm_phaseAngle A,hZA⟩
  let S:=actualLandedPhases d hd r z
  have hAllShort:∀u∈S,u^(d^p)=u:=fun u hu=>
    periodic_anchor_forces_every_landing_phase hd hr hzExact (hzμ.trans_ne one_ne_zero) hb.1 hZA'.1 hu.1 hZA'.2 hu.2 hAP
  have hTwo:∃B∈S,∀u∈S,u=phaseAngle A∨u=B:=by
    by_cases hOther:∃B∈S,B≠phaseAngle A
    · obtain ⟨B,hB,hBne⟩:=hOther
      obtain ⟨θ,hθ⟩:=exists_real_angle hB.1
      have hθL:θ∈landingAngles d hd r z:=by change Tendsto (DynamicalRays.rayPt _ r (phaseAngle θ)) _ _;rw [hθ];exact hB.2
      have hCard:=actual_nonzero_primitive_orbit_phase_count hd hr hzExact (hzμ.trans_ne one_ne_zero) hZA hθL
        (by rw [hθ];exact hBne.symm) hAP hAM 0
      rw [orbitPoint_zero] at hCard
      have he:S={phaseAngle A,B}:=exact_pair_of_card_two hCard hZA' hB hBne.symm
      exact ⟨B,hB,fun u hu=>by rw [he] at hu;exact hu⟩
    · refine ⟨phaseAngle A,hZA',fun u hu=>Or.inl ?_⟩
      by_contra hn;exact hOther ⟨u,hu,hn⟩
  obtain ⟨B,hB,hAll⟩:=hTwo
  refine ⟨B,hB.1,hAllShort B hB,?_⟩
  intro u hu
  obtain ⟨huN,huP,w,hw,hwμ,hwL⟩:=hu
  obtain ⟨j,hj⟩:=neutral_periodic_point_same_orbit hd hzExact (by rw [hzμ,norm_one]) hw hwμ.le
  let k:=j%p
  have hk:k < p:=Nat.mod_lt _ hb.1
  have hwK:w=orbitPoint d r z k:=by rw [←hj,orbitPoint_mod_period hzExact.periodic j]
  let v:=u^(d^(p-k))
  have hvL:v∈S:=by
    refine ⟨by simp [v,norm_pow,huN],?_⟩
    have h:=image_ray_lands hd (globalChart d hd) hr huN (p-k) hwL
    rw [hwK,←orbitPoint_add,show p-k+k=p by omega,hzExact.periodic.2] at h
    exact h
  have hvEq:u=v^(d^k):=by
    dsimp [v]
    rw [←pow_mul,←pow_add,show p-k+k=p by omega,huP]
  rcases hAll v hvL with he|he
  · exact Or.inl ⟨k,hk,hvEq.trans (congrArg (fun t:ℂ=>t^(d^k)) he)⟩
  · exact Or.inr ⟨k,hk,hvEq.trans (congrArg (fun t:ℂ=>t^(d^k)) he)⟩

end GeneralMultibrot.ActualNeutralShortOrbits
