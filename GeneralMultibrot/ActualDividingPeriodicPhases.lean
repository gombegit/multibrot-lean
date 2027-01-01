/- All actual Q-periodic external phases whose landing vertex has a
nontrivial full portrait. This finite forward-invariant phase family
contains every full dividing portrait of compatible angular period,
and crucially introduces no singleton-ray slit. -/
module
public import GeneralMultibrot.ActualFinitePrefixAbsoluteNonreturn
public import GeneralMultibrot.ActualFiniteLandingPortrait
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualFinitePrefixAbsoluteNonreturn
namespace GeneralMultibrot.ActualDividingPeriodicPhases
set_option maxHeartbeats 1500000

def dividingPhases (d:ℕ)(hd:2≤d)(c:ℂ)(Q:ℕ):Set ℂ:=
  {u|u∈eventualPhaseSet d 0 Q∧∃x:ℂ,u∈actualLandedPhases d hd c x∧(actualLandedPhases d hd c x).Nontrivial}

theorem dividing_finite {d Q:ℕ}(hd:2≤d)(hQ:0<Q)(c:ℂ):(dividingPhases d hd c Q).Finite:=
  (eventualPhaseSet_finite hd hQ).subset (fun _ hu=>hu.1)

theorem full_dividing_subset {d Q:ℕ}(hd:2≤d){c x:ℂ}
    (hP:∀u∈actualLandedPhases d hd c x,u^(d^Q)=u)
    (hTwo:(actualLandedPhases d hd c x).Nontrivial):
    actualLandedPhases d hd c x⊆dividingPhases d hd c Q:=by
  intro u hu
  exact ⟨⟨hu.1,by simpa using hP u hu⟩,x,hu,hTwo⟩

theorem dividing_periodic_mark {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c x u:ℂ}(hc:c∈multibrotSet d)
    (hu:u∈eventualPhaseSet d 0 Q)(hx:u∈actualLandedPhases d hd c x):
    PeriodicPointOfPeriod d c x Q:=by
  refine ⟨hQ,?_⟩
  have h:=image_ray_lands hd (globalChart d hd) hc hx.1 Q hx.2
  have hp:u^(d^Q)=u:=by simpa using hu.2
  rw [hp] at h
  exact tendsto_nhds_unique h hx.2

theorem dividing_is_full {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c x u:ℂ}(hc:c∈RepellingInfinite d)
    (hu:u∈dividingPhases d hd c Q)(hx:u∈actualLandedPhases d hd c x):
    actualLandedPhases d hd c x⊆dividingPhases d hd c Q∧
      (actualLandedPhases d hd c x).Nontrivial:=by
  obtain ⟨hU,y,hy,hTwo⟩:=hu
  have hxy:x=y:=tendsto_nhds_unique hx.2 hy.2
  have hP:=dividing_periodic_mark hd hQ hc.1 hU hx
  let p:=Function.minimalPeriod (criticalIter d c) x
  have hp:ExactPeriodicPoint d c x p:=periodicPoint_minimalPeriod hP
  have hμ:cycleMultiplier d c x p≠0:=norm_ne_zero_iff.1 (ne_of_gt (zero_lt_one.trans (hc.2.1 x p hp.periodic)))
  have hAll(v:ℂ)(hv:v∈actualLandedPhases d hd c x):v^(d^Q)=v:=
    periodic_anchor_forces_every_landing_phase hd hc.1 hp hμ hQ hx.1 hv.1 hx.2 hv.2 (by simpa using hU.2)
  have hT:(actualLandedPhases d hd c x).Nontrivial:=hxy.symm ▸ hTwo
  exact ⟨full_dividing_subset hd hAll hT,hT⟩

theorem dividing_forward {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈RepellingInfinite d):
    MapsTo (fun u:ℂ=>u^d) (dividingPhases d hd c Q) (dividingPhases d hd c Q):=by
  intro u hu
  obtain ⟨hU,x,hx,v,hv,w,hw,hvw⟩:=hu
  have hP:=dividing_periodic_mark hd hQ hc.1 hU hx
  have hx0:x≠0:=by
    intro he
    exact critical_orbit_cannot_meet_preperiodic hc (m:=0) (n:=Q) hQ (by simpa using hP.2) 0 (by simpa [criticalOrbit_zero] using he.symm)
  have hμ:cycleMultiplier d c x 1≠0:=by
    intro h
    obtain ⟨i,hi,he⟩:=(cycleMultiplier_eq_zero_iff hd c x 1).1 h
    exact hx0 (by simpa [show i=0 by omega] using he)
  have hLand(a:ℂ)(ha:a∈actualLandedPhases d hd c x):a^d∈actualLandedPhases d hd c (criticalIter d c x):=by
    refine ⟨by rw [norm_pow,ha.1,one_pow],?_⟩
    simpa only [pow_one,orbitPoint,iterate_one] using image_ray_lands hd (globalChart d hd) hc.1 ha.1 1 ha.2
  have hNe:v^d≠w^d:=fun he=>hvw (landing_power_injective hd (globalChart d hd) hc.1 hμ hv.1 hw.1 hv.2 hw.2 (by simpa using he))
  exact ⟨by simpa only [pow_one] using eventualPhaseSet_pow_forward hU 1,
    criticalIter d c x,hLand u hx,⟨v^d,hLand v hv,w^d,hLand w hw,hNe⟩⟩

theorem dividing_period_mono {d Q Q':ℕ}(hd:2≤d){c:ℂ}(h:Q∣Q'):
    dividingPhases d hd c Q⊆dividingPhases d hd c Q':=by
  intro u hu
  exact ⟨eventual_phase_mono le_rfl h hu.1,hu.2⟩

theorem pulled_dividing_mono {d D D' Q Q':ℕ}(hd:2≤d){c:ℂ}(hc:c∈RepellingInfinite d)(hQ:0<Q')
    (hD:D≤D')(h:Q∣Q'):
    pulledPhases d D (dividingPhases d hd c Q)⊆pulledPhases d D' (dividingPhases d hd c Q'):=by
  intro u hu
  have he:u^(d^D)∈dividingPhases d hd c Q':=dividing_period_mono hd h hu.2
  exact ActualPrimitiveNestCutAvoidance.pulledPhases_mono_depth d (dividing_forward hd hQ hc) hD ⟨hu.1,he⟩

end GeneralMultibrot.ActualDividingPeriodicPhases
