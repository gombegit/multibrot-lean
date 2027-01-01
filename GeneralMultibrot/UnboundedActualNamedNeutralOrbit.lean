/- The actual parabolic orbit is unique, and a single actual parameter
ray of exact satellite period anchors every indifferent dynamic ray. -/
module
public import GeneralMultibrot.UnboundedNeutralCompletePortrait
public import GeneralMultibrot.ParabolicParameterPhaseExact
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualNamedNeutralOrbit
open ActualDynamicalBoettcher ActualParameterBoettcher ExteriorCovering
open ActualPeriodicParameterLanding ActualDynamicalRayOrder ActualCoLandingPeriod
open ActualShortestPortraitSector UnboundedNeutralCompletePortrait PeriodicParameterExclusion ActualRayReturnOrder
open DynamicalRays ParameterRaysCore ParabolicParameterPhaseExact UnramifiedRaySwitch
set_option maxHeartbeats 1800000

theorem neutral_periodic_point_same_orbit {d p N:ℕ} (hd:2≤d)
    {c b z:ℂ}(hb:ExactPeriodicPoint d c b p)(hμ:‖cycleMultiplier d c b p‖≤1)
    (hz:PeriodicPointOfPeriod d c z N)(hν:‖cycleMultiplier d c z N‖≤1):
    ∃ i:ℕ,orbitPoint d c b i=z:=by
  let m:=minimalPeriod (criticalIter d c) z
  have hm:ExactPeriodicPoint d c z m:=periodicPoint_minimalPeriod hz
  have hDiv:m∣N:=(show IsPeriodicPt (criticalIter d c) N z from hz.2).minimalPeriod_dvd
  obtain ⟨k,hk⟩:=hDiv
  have hk0:k≠0:=by intro he;rw [he,mul_zero] at hk;exact hz.1.ne' hk
  have hν':‖cycleMultiplier d c z m‖≤1:=by
    by_contra! hBad
    rw [hk,cycleMultiplier_multiple hm.periodic,norm_pow] at hν
    exact (not_lt_of_ge hν) (one_lt_pow₀ hBad hk0)
  exact LevinMixed.nonrepelling_cycles_same_orbit hd hb hm hμ hν'

theorem actual_neutral_rays_named_orbit {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c)
    {r b:ℂ}(hb:ExactPeriodicPoint d r b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) q)
    {A:ℝ}(hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hLand:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r)):
    ∀ u:ℂ,‖u‖=1→(∃ z,PeriodicPointOfPeriod d r z (p*q)∧‖cycleMultiplier d r z (p*q)‖=1∧
        Tendsto (DynamicalRays.rayPt (fun t=>globalChi d hd t.1 t.2) r u) (𝓝[>]0) (𝓝 z))→
      ∃ i<p*q,u=(phaseAngle A)^(d^i):=by
  have hn:0<p*q:=Nat.mul_pos hb.1 (by omega)
  have hρ:‖cycleMultiplier d r b p‖=1:=Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one (by omega)
  have hr:r∈multibrotSet d:=ray_landing_mem hd E (norm_phaseAngle A) hLand
  have hAL:PeriodicLanded E r (phaseAngle A):=⟨norm_phaseAngle A,⟨p*q,hn,hAP⟩,hLand⟩
  have hAM:∀ j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j:=by
    intro j hj he
    exact Nat.le_of_dvd hj ((parabolic_parameter_landed_phase_exact_period hd (by omega:0<q) E hE hb hPrim hAL).2 j hj he)
  have hCl:r∈closure (phaseParameters d (fun t=>globalPhi d hd t.1 t.2) (phaseAngle A)):=by
    apply mem_closure_of_tendsto hLand
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_parameter_ray_in_phase hd E hE (norm_phaseAngle A) ht
  obtain ⟨z,hZ,hZμ,hZA⟩:=periodic_phase_cluster_has_indifferent_landing hd hr (norm_phaseAngle A) hn hAP hCl
  obtain ⟨i,hi⟩:=neutral_periodic_point_same_orbit hd hb hρ.le hZ hZμ.le
  have hzExact:ExactPeriodicPoint d r z p:=hi ▸ exact_periodic_shift hb i
  have hzμ:‖cycleMultiplier d r z p‖=1:=by rw [←hi,cycleMultiplier_periodic_shift hb.periodic,hρ]
  have hzμ0:cycleMultiplier d r z p≠0:=norm_ne_zero_iff.1 (hzμ.trans_ne one_ne_zero)
  have hAll:=actual_nonzero_satellite_complete_angles hd hq hr hzExact hzμ0 hZA hAP hAM
  intro u hu hU
  obtain ⟨w,hw,hwμ,hwU⟩:=hU
  obtain ⟨j,hj⟩:=neutral_periodic_point_same_orbit hd hzExact hzμ.le hw hwμ.le
  obtain ⟨B,hB⟩:=exists_real_angle hu
  have hBL:B∈landingAngles d hd r (orbitPoint d r z j):=by rw [hj];change Tendsto (DynamicalRays.rayPt _ r (phaseAngle B)) (𝓝[>]0) (𝓝 w);rw [hB];exact hwU
  simpa only [hB] using hAll j B hBL

end GeneralMultibrot.UnboundedActualNamedNeutralOrbit
