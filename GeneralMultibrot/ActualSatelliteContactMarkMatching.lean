/-
A physical shared phase contact continued from a satellite center
towards its unique characteristic attachment is the genuine
unramified parent mark, not an arbitrarily chosen periodic branch.
-/
module
public import GeneralMultibrot.ActualRootDoubleRayUnique
public import GeneralMultibrot.ActualContactRadialAttachment
public import GeneralMultibrot.CenterBoundaryMarkRadialPath
public import GeneralMultibrot.SatelliteCenterBoundaryRays
public import GeneralMultibrot.CenterContactClassification
public import GeneralMultibrot.SatelliteTwoParameterRays
public import GeneralMultibrot.RayNormalFamily

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.SatelliteCenterBoundaryRays GeneralMultibrot.SatelliteTwoParameterRays
open GeneralMultibrot.CenterContactClassification GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.CenterBoundaryMarkRadialPath
open GeneralMultibrot.ActualContactRadialAttachment
open GeneralMultibrot.ActualRootDoubleRayUnique
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.UnboundedParameterChart
namespace GeneralMultibrot.ActualSatelliteContactMarkMatching
set_option maxHeartbeats 2200000

/-- A continuous simple periodic root along a hyperbolic connected
interval keeps each return identity it has at any one parameter. -/
theorem hyperbolic_path_return_persists {d n m:ℕ} (hd:2≤d) (hn:0<n)
    {C z:ℝ→ℂ}
    (hC:ContinuousOn C (Ico 0 1)) (hz:ContinuousOn z (Ico 0 1))
    (hH:∀t∈Ico (0:ℝ) 1,HasAttractingCycle d (C t))
    (hZ:∀t∈Ico (0:ℝ) 1,orbitPoint d (C t) (z t) n=z t)
    {t₀:ℝ} (ht₀:t₀∈Ico 0 1)
    (hInit:orbitPoint d (C t₀) (z t₀) m=z t₀):
    ∀t∈Ico (0:ℝ) 1,orbitPoint d (C t) (z t) m=z t:=by
  let J:=Ico (0:ℝ) 1
  have hJ:IsConnected J:=⟨⟨0,by norm_num [J]⟩,isPreconnected_Ico⟩
  letI : ConnectedSpace J:=isConnected_iff_connectedSpace.1 hJ
  let f:J→ℂ:=fun t=>z t
  let g:J→ℂ:=fun t=>orbitPoint d (C t) (z t) m
  let A:J→ℂ:=fun t=>C t
  have hAC:Continuous A:=continuousOn_iff_continuous_domRestrict.1 hC
  have hf:Continuous f:=continuousOn_iff_continuous_domRestrict.1 hz
  have hg:Continuous g:=(continuous_orbitPoint_joint d m).comp (hAC.prodMk hf)
  have hG:∀t:J,orbitPoint d (A t) (g t) n=g t:=by
    intro t
    dsimp [A,g]
    rw [←orbitPoint_add,add_comm n m,orbitPoint_add,hZ _ t.2]
  have hF:∀t:J,orbitPoint d (A t) (f t) n=f t:=fun t=>hZ _ t.2
  have hM:∀t:J,cycleMultiplier d (A t) (f t) n≠1:=fun t he=>
    attracting_excludes_neutral hd (hH t t.2) ⟨n,f t,⟨hn,hF t⟩,by rw [he,norm_one]⟩
  have h0:f ⟨t₀,ht₀⟩=g ⟨t₀,ht₀⟩:=hInit.symm
  have hEq:=continuous_mark_lifts_agree (d:=d) (n:=n) hAC hf hg hF hG hM h0
  exact fun t ht=>(hEq ⟨t,ht⟩).symm

/-- At a genuine satellite attachment, any hyperbolic continuous
marked child-return branch with smaller exact initial period and
neutral limiting return multiplier is the simple parent-period mark.
The existence of an actual near-end matching point is part of the
output; no assumption on convergence to a chosen parent phase. -/
theorem actual_contact_matches_parent_mark_along_path {d p k g:ℕ}
    (hd:2≤d) (hk:2≤k) {r b:ℂ}
    (hb:ExactPeriodicPoint d r b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k)
    {C z:ℝ→ℂ} (hC:ContinuousOn C (Ico 0 1)) (hz:ContinuousOn z (Ico 0 1))
    (hH:∀t∈Ico (0:ℝ) 1,HasAttractingCycle d (C t))
    (hZ:∀t∈Ico (0:ℝ) 1,orbitPoint d (C t) (z t) (p*k)=z t)
    (hg:ExactPeriodicPoint d (C 0) (z 0) g) (hgN:g<p*k)
    (hEnd:Tendsto C (𝓝[<] (1:ℝ)) (𝓝 r))
    (hμ:Tendsto (fun t=>‖cycleMultiplier d (C t) (z t) (p*k)‖) (𝓝[<] (1:ℝ)) (𝓝 1)):
    g=p ∧ ∃ i:ℕ,∃ γ:ℂ→ℂ,
      γ r=orbitPoint d r b i ∧ AnalyticAt ℂ γ r ∧
      (∀ᶠ a in 𝓝 r,orbitPoint d a (γ a) p=γ a) ∧
      (∃ 𝒰:Ultrafilter ℝ,(𝒰:Filter ℝ)≤𝓝[<](1:ℝ) ∧
        Tendsto z 𝒰 (𝓝 (γ r)) ∧ ∀ᶠ t in 𝒰,z t=γ (C t)):=by
  have hN:0<p*k:=Nat.mul_pos hb.1 (by omega)
  have h0:(0:ℝ)∈Ico 0 1:=by norm_num
  have hGP:=hyperbolic_path_return_persists hd hN hC hz hH hZ h0 hg.periodic.2
  let 𝒰:Ultrafilter ℝ:=Ultrafilter.of (𝓝[<](1:ℝ))
  have h𝒰:(𝒰:Filter ℝ)≤𝓝[<](1:ℝ):=Ultrafilter.of_le _
  have hev:∀ᶠ t in 𝒰,t∈Ico (0:ℝ) 1:=(show ∀ᶠ t:ℝ in 𝓝[<](1:ℝ),t∈Ico 0 1 from Ico_mem_nhdsLT zero_lt_one).filter_mono h𝒰
  have hCt:Tendsto C 𝒰 (𝓝 r):=hEnd.mono_left h𝒰
  have hmT:Tendsto (fun t=>‖cycleMultiplier d (C t) (z t) (p*k)‖) 𝒰 (𝓝 1):=hμ.mono_left h𝒰
  have hBound:∀ᶠ t in 𝒰,‖z t‖≤2+‖r‖:=by
    filter_upwards [hev,hCt.eventually (ball_mem_nhds r one_pos)] with t ht hct
    have hK:z t∈filledJuliaSet d (C t):=periodicPoint_bounded_orbit ⟨hN,hZ _ ht⟩
    have hB:=mem_closedBall_zero_iff.1 (filledJuliaSet_subset_closedBall hd (C t) hK)
    have hCtri:=norm_sub_le (C t-r) (-r)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hCtri
    have hcR:=mem_ball_iff_norm.1 hct
    linarith
  obtain ⟨q,hqt,_⟩:=RayNormalFamily.exists_lim hBound
  have hCZ:=hCt.prodMk_nhds hqt
  have hqN:orbitPoint d r q (p*k)=q:=by
    have hT: Tendsto (fun t=>orbitPoint d (C t) (z t) (p*k)) 𝒰 (𝓝 (orbitPoint d r q (p*k))):=
      (continuous_orbitPoint_joint d (p*k)).continuousAt.tendsto.comp hCZ
    exact tendsto_nhds_unique hT (hqt.congr' (hev.mono fun t ht=>(hZ t ht).symm))
  have hqG:orbitPoint d r q g=q:=by
    have hT:Tendsto (fun t=>orbitPoint d (C t) (z t) g) 𝒰 (𝓝 (orbitPoint d r q g)):=
      (continuous_orbitPoint_joint d g).continuousAt.tendsto.comp hCZ
    exact tendsto_nhds_unique hT (hqt.congr' (hev.mono fun t ht=>(hGP t ht).symm))
  have hqμ:‖cycleMultiplier d r q (p*k)‖=1:=
    tendsto_nhds_unique ((continuous_cycleMultiplier_joint d (p*k)).norm.continuousAt.tendsto.comp hCZ) hmT
  have hξN:‖cycleMultiplier d r b p‖=1:=Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one (by omega)
  obtain ⟨i,hi⟩:=nonrepelling_periodic_iterates_same_orbit hd hb.periodic ⟨hN,hqN⟩ hξN.le hqμ.le
  have hqP:ExactPeriodicPoint d r q p:=hi ▸ exact_periodic_shift hb i
  have hpg:p∣g:=by
    have hh: (Function.minimalPeriod (criticalIter d r) q)∣g:=
      (show IsPeriodicPt (criticalIter d r) g q from hqG).minimalPeriod_dvd
    rwa [hqP.2] at hh
  obtain ⟨l,hl⟩:=hpg
  have hl0:0<l:=by
    by_contra! h
    have hg0:=hg.1
    have hl0':l=0:=by omega
    rw [hl0',mul_zero] at hl
    omega
  have hlK:l<k:=by
    rw [hl] at hgN
    exact Nat.lt_of_mul_lt_mul_left hgN
  have hqPμ:cycleMultiplier d r q p=cycleMultiplier d r b p:=by rw [←hi,cycleMultiplier_periodic_shift hb.periodic]
  have hqPGμ:cycleMultiplier d r q g≠1:=by
    rw [hl,cycleMultiplier_multiple hqP.periodic,hqPμ]
    intro h
    exact (not_le_of_gt hlK) (Nat.le_of_dvd hl0 (hPrim.dvd_of_pow_eq_one _ h))
  have hqPμ1:cycleMultiplier d r q p≠1:=by
    rw [hqPμ];intro h
    exact (by omega:¬ k≤1) (Nat.le_of_dvd one_pos (hPrim.dvd_of_pow_eq_one 1 (by rw [pow_one,h])))
  obtain ⟨γ,hγ0,hγ,hfix⟩:=exists_analytic_periodic_branch hqP.periodic.2 hqPμ1
  have hγT:Tendsto (fun t=>γ (C t)) 𝒰 (𝓝 q):=by rw [←hγ0];exact hγ.continuousAt.tendsto.comp hCt
  have hnear:∀ᶠ t in 𝒰,z t=γ (C t):=by
    have hLoc:∀ᶠ t in 𝒰, orbitPoint d (C t) (γ (C t)) g=γ (C t):=by
      filter_upwards [hCt.eventually hfix] with t ht
      rw [hl]
      exact (show IsPeriodicPt (criticalIter d (C t)) p (γ (C t)) from ht).mul_const l
    have hS:∀ᶠ t in 𝒰,orbitPoint d (C t) (z t) g=z t→
        orbitPoint d (C t) (γ (C t)) g=γ (C t)→z t=γ (C t):=
      (hCt.prodMk_nhds (hqt.prodMk_nhds hγT)).eventually (simplePeriodic_unique_near hqPGμ)
    filter_upwards [hS,hev,hLoc] with t hS' ht hLoc'
    exact hS' (hGP t ht) hLoc'
  obtain ⟨t,⟨ht,htEq⟩,htFix⟩:=((hev.and hnear).and (hCt.eventually hfix)).exists
  have htP:orbitPoint d (C t) (z t) p=z t:=by rwa [htEq]
  have hPP:=hyperbolic_path_return_persists hd hN hC hz hH hZ ht htP
  have hgD:g∣p:=by
    have hv:Function.minimalPeriod (criticalIter d (C 0)) (z 0)∣p:=
      (show IsPeriodicPt (criticalIter d (C 0)) p (z 0) from hPP 0 h0).minimalPeriod_dvd
    rwa [hg.2] at hv
  exact ⟨Nat.dvd_antisymm hgD ⟨l,hl⟩,i,γ,hγ0.trans hi.symm,hγ,hfix,𝒰,h𝒰,by rwa [hγ0],hnear⟩


/-- The actual shared contact of the critical-value phase at any
genuine satellite center with nonempty contact set has exactly the
parent period. Its continuous hyperbolic deformation reaches the
named parent attachment and matches the parent analytic mark near
that point. This is independent of a prescribed tuning picture. -/
theorem actual_satellite_center_physical_parent_match {d p k:ℕ}
    (hd:2≤d) (hk:2≤k) (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c)
    {c r b:ℂ} (hc:IsCenter d c (p*k)) (hContact:(phaseContacts d c (p*k) 0).Nonempty)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d r b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k) :
    ∃ q∈phaseContacts d c (p*k) 1,ExactPeriodicPoint d c q p ∧
      ∃ C z:ℝ→ℂ,C 0=c∧z 0=q ∧ ContinuousOn C (Ico 0 1) ∧ ContinuousOn z (Ico 0 1) ∧
        (∀t∈Ico (0:ℝ) 1,HasAttractingCycle d (C t)) ∧
        (∀t∈Ico (0:ℝ) 1,orbitPoint d (C t) (z t) (p*k)=z t) ∧
        Tendsto C (𝓝[<](1:ℝ)) (𝓝 r) ∧
        ∃ i:ℕ,∃ γ:ℂ→ℂ,γ r=orbitPoint d r b i ∧ AnalyticAt ℂ γ r ∧
          (∀ᶠ a in 𝓝 r,orbitPoint d a (γ a) p=γ a) ∧
          ∃ 𝒰:Ultrafilter ℝ,(𝒰:Filter ℝ)≤𝓝[<](1:ℝ) ∧
            Tendsto z 𝒰 (𝓝 (γ r)) ∧ ∀ᶠ t in 𝒰,z t=γ (C t):=by
  have hN:2≤p*k:=by have hp:=hb.1;nlinarith
  obtain ⟨q₀,g,hg,hgN,hgDiv,hgRep,hContacts,_⟩:=actual_center_contact_classification hd hc hContact
  let q:=orbitPoint d c q₀ 1
  have hq:q∈phaseContacts d c (p*k) 1:=by rw [hContacts];exact mem_singleton _
  have hqg:ExactPeriodicPoint d c q g:=exact_periodic_shift hg 1
  obtain ⟨hqFr,hqFix,hqRep,α,β,hAB,hB1,hA,hB,hne,hAP,hBP⟩:=
    actual_shared_center_boundary_rays hd hc hN hq
  obtain ⟨r',hr'Closure,hr'P,C,z,hC0,hz0,hC,hz,hH,hZP,hEnd,hCne,hμ⟩:=
    actual_center_boundary_mark_radial_path hd hc hN hqFr hqFix hqRep
  have hRep:1<‖cycleMultiplier d (C 0) (z 0) (p*k)‖:=by rw [hC0,hz0];exact hqRep
  have hα:α∈landingAngles d hd (C 0) (z 0):=by rw [hC0,hz0];exact hA
  have hβ:β∈landingAngles d hd (C 0) (z 0):=by rw [hC0,hz0];exact hB
  obtain ⟨hPar,u,v,huv,hu,hv⟩:=
    neutral_contact_radial_limit_has_two_periodic_rays hd E hE hC hz hH hZP (by omega:0<p*k)
      hRep hα hβ hne hAP hEnd hCne hμ
  have hbN:PeriodicPointOfPeriod d r b (p*k):=⟨by omega,
    (show IsPeriodicPt (criticalIter d r) p b from hb.periodic.2).mul_const k⟩
  have hbμ:cycleMultiplier d r b (p*k)=1:=by rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  have hrR:=satellite_parabolic_has_two_parameter_rays hd hk E hE hb hPrim
  have he:r'=r:=actual_two_ray_boundary_unique hd (by omega:0<p*k) E hE hc (by omega:1<p*k)
    hr'Closure hr hPar ⟨b,hbN,hbμ⟩ ⟨u,v,huv,hu,hv⟩ hrR
  have hEnd':Tendsto C (𝓝[<](1:ℝ)) (𝓝 r):=he ▸ hEnd
  have hg':ExactPeriodicPoint d (C 0) (z 0) g:=by rw [hC0,hz0];exact hqg
  obtain ⟨heq,hPath⟩:=actual_contact_matches_parent_mark_along_path hd hk hb hPrim hC hz hH hZP
    hg' hgN hEnd' hμ
  exact ⟨q,hq,heq ▸ hqg,C,z,hC0,hz0,hC,hz,hH,hZP,hEnd',hPath⟩

end GeneralMultibrot.ActualSatelliteContactMarkMatching
