/- A newly born exact-period-q cycle near the fixed-parent satellite
root cannot carry any dynamical q-periodic phase on the physical
base side. Complete neutral portrait at the root and persistence
of every other repelling ray handle the entire finite phase set. -/
module
public import GeneralMultibrot.UnboundedActualNamedNeutralOrbit
public import GeneralMultibrot.ActualRepellingPairPersistence
public import GeneralMultibrot.PeriodicRaySnail
public import GeneralMultibrot.ActualEventualPhaseForbidden
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnboundedActualNamedNeutralOrbit GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualRepellingPairPersistence GeneralMultibrot.RationalRayLanding GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.UnbrokenPeriodicProfile
namespace GeneralMultibrot.ActualSatelliteNewbornNoShort
set_option maxHeartbeats 1800000

theorem actual_newborn_no_short_phase {d q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {U:Set ℂ}{r b:ℂ}(hr:r∈multibrotSet d)
    (hb:ExactPeriodicPoint d r b 1)(hPrim:IsPrimitiveRoot (cycleMultiplier d r b 1) q)
    {A:ℝ}(hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAL:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    {X:ℂ→ℂ}(hXt:Tendsto X (𝓝[U]r) (𝓝 b))
    (hX:∀ᶠ c in 𝓝[U]r,¬IsFixedPt (criticalIter d c) (X c))
    (hMark:∀c∈U∩multibrotSet d,∃Y:ℂ,IsFixedPt (criticalIter d c) Y∧
      Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A)) (𝓝[>]0) (𝓝 Y)):
    ∀ᶠ c in 𝓝[U]r,c∈multibrotSet d→∀u:ℂ,‖u‖=1→u^(d^q)=u→
      ¬Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 (X c)):=by
  have hq0:0<q:=by omega
  let χ:=fun (p : ℂ × ℂ) =>globalChi d hd p.1 p.2
  let S:=eventualPhaseSet d 0 q
  have hS:S.Finite:=eventualPhaseSet_finite hd hq0
  have hOne(u:ℂ)(hu:u∈S):
      ∀ᶠ c in 𝓝[U]r,c∈multibrotSet d→
        ¬Tendsto (DynamicalRays.rayPt χ c u) (𝓝[>]0) (𝓝 (X c)):=by
    have huP:u^(d^q)=u:=by simpa using hu.2
    obtain ⟨z,hz,_,hzL⟩:=periodic_ray_lands hd (globalChart d hd) hr hu.1 hq0 huP
    have hSn:=PeriodicRaySnail.periodic_ray_snail hd (globalChart d hd) hr hu.1 hq0 huP hzL
    rw [deriv_iterate_eq_cycleMultiplier] at hSn
    rcases hSn with hNeutral|hRep
    · have hZN:‖cycleMultiplier d r z q‖=1:=by rw [hNeutral,norm_one]
      have hzN:PeriodicPointOfPeriod d r z q:=⟨hq0,hz⟩
      obtain ⟨i,hi,he⟩:=actual_neutral_rays_named_orbit hd hq E hE hb hPrim
        (by simpa using hAP) hAL u hu.1
        ⟨z,by simpa only [one_mul] using hzN,by simpa only [one_mul] using hZN,hzL⟩
      filter_upwards [hX,self_mem_nhdsWithin] with c hxc hc hcM hxcL
      obtain ⟨Y,hY,hYL⟩:=hMark c ⟨hc,hcM⟩
      have hYe:=image_ray_lands hd (globalChart d hd) hcM (norm_phaseAngle A) i hYL
      rw [←he,show orbitPoint d c Y i=Y from hY.iterate i] at hYe
      have hEq:X c=Y:=tendsto_nhds_unique hxcL hYe
      exact hxc (hEq.symm ▸ hY)
    · have hzb:z≠b:=by
        intro h
        subst z
        have hM:cycleMultiplier d r b q=1:=by
          rw [show q=1*q by omega,cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
        rw [hM,norm_one] at hRep
        exact (lt_irrefl _) hRep
      obtain ⟨ψ,hψ0,hψ,hψfix⟩:=exists_periodic_branch hz
        (fun he=>by rw [he,norm_one] at hRep;exact (lt_irrefl _) hRep)
      have hL:=eventually_unbroken_ray_lands_on_repelling_branch hd hr hu.1 hq0 huP hz hRep hzL hψ hψ0 hψfix
      have hψt:Tendsto ψ (𝓝[U]r) (𝓝 z):=hψ0 ▸ hψ.tendsto.mono_left nhdsWithin_le_nhds
      have hNe:∀ᶠ c in 𝓝[U]r,ψ c≠X c:=by
        have hN: (z,b)∈(diagonal ℂ)ᶜ:=hzb
        exact (hψt.prodMk_nhds hXt).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds hN)
      filter_upwards [nhdsWithin_le_nhds hL,hNe] with c hL' hNe' hcM hxc
      have hLw:=hL'.2
      rw [show actualPeriodicRay d χ c u q=DynamicalRays.rayPt χ c u from by
        funext t;rw [actualPeriodicRay,dif_pos hcM]] at hLw
      exact hNe' (tendsto_nhds_unique hLw hxc)
  have hAll:=hS.eventually_all.2 hOne
  exact hAll.mono fun c hc hcM u hu huP=>hc u ⟨hu,by simpa using huP⟩ hcM

end GeneralMultibrot.ActualSatelliteNewbornNoShort
