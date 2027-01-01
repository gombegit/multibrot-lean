/-
A sibling repelling exact child-period cycle cannot coalesce at
the true satellite root while an actual attracting child cycle
is also approaching it. This uses every nearby root captured by
the actual analytic graph and a literal k+1 vs k contradiction.
-/
module
public import GeneralMultibrot.ActualSatelliteLocalRootCount
public import GeneralMultibrot.ActualSatelliteContactMarkMatching
public import GeneralMultibrot.CenterPrimitiveRayDivider
public import GeneralMultibrot.CenterContactDichotomy
public import GeneralMultibrot.ActualContactRadialAttachment
public import GeneralMultibrot.SatelliteTwoParameterRays

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualSatelliteLocalRootCount
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactDichotomy
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ActualPeriodicParameterLanding
open GeneralMultibrot.CenterPrimitiveRayDivider GeneralMultibrot.CenterPrimitiveHull
open GeneralMultibrot.CenterMarkedCoordinates GeneralMultibrot.CenterBoundaryMarkRadialPath
open GeneralMultibrot.ActualContactRadialAttachment GeneralMultibrot.ActualRootDoubleRayUnique
open GeneralMultibrot.SatelliteTwoParameterRays GeneralMultibrot.ActualSatelliteContactMarkMatching
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualWakeHyperbolicSupport GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnramifiedRaySwitch
namespace GeneralMultibrot.ActualSatelliteNoSecondChildLimit
set_option maxHeartbeats 2400000

theorem actual_satellite_no_second_child_neutral_limit {d p k:ℕ} (hd:2≤d) (hk:2≤k)
    {r b:ℂ} (hb:ExactPeriodicPoint d r b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k)
    {ι:Type*} (𝒰:Ultrafilter ι) {C z a:ι→ℂ}
    (hC:Tendsto C 𝒰 (𝓝 r))
    (hz:∀ᶠ t in 𝒰,ExactPeriodicPoint d (C t) (z t) (p*k)∧1≤‖cycleMultiplier d (C t) (z t) (p*k)‖)
    (hμ:Tendsto (fun t=>‖cycleMultiplier d (C t) (z t) (p*k)‖) 𝒰 (𝓝 1))
    (ha:∀ᶠ t in 𝒰,ExactPeriodicPoint d (C t) (a t) (p*k)∧‖cycleMultiplier d (C t) (a t) (p*k)‖<1):
    False:=by
  classical
  let N:=p*k
  have hN:0<N:=Nat.mul_pos hb.1 (by omega)
  have hpN:p<N:=by dsimp [N];have hp:=hb.1;nlinarith
  have hBound {u:ι→ℂ} (hU:∀ᶠ t in 𝒰,PeriodicPointOfPeriod d (C t) (u t) N):
      ∀ᶠ t in 𝒰,‖u t‖≤2+‖r‖:=by
    filter_upwards [hU,hC.eventually (ball_mem_nhds r one_pos)] with t ht hct
    have hK:u t∈filledJuliaSet d (C t):=periodicPoint_bounded_orbit ht
    have hB:=mem_closedBall_zero_iff.1 (filledJuliaSet_subset_closedBall hd (C t) hK)
    have hCtri:=norm_sub_le (C t-r) (-r)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hCtri
    have hcR:=mem_ball_iff_norm.1 hct
    linarith
  obtain ⟨v,hv,_⟩:=RayNormalFamily.exists_lim (hBound (hz.mono fun t ht=>ht.1.periodic))
  obtain ⟨w,hw,_⟩:=RayNormalFamily.exists_lim (hBound (ha.mono fun t ht=>ht.1.periodic))
  have hLimPer {u:ι→ℂ} {x:ℂ} (hT:Tendsto u 𝒰 (𝓝 x))
      (hU:∀ᶠ t in 𝒰,PeriodicPointOfPeriod d (C t) (u t) N):
      PeriodicPointOfPeriod d r x N:=by
    have hDir:Tendsto (fun t=>orbitPoint d (C t) (u t) N) 𝒰 (𝓝 (orbitPoint d r x N)):=
      (continuous_orbitPoint_joint d N).continuousAt.tendsto.comp (hC.prodMk_nhds hT)
    exact ⟨hN,tendsto_nhds_unique hDir (hT.congr' (hU.mono fun t ht=>ht.2.symm))⟩
  have hvN:=hLimPer hv (hz.mono fun t ht=>ht.1.periodic)
  have hwN:=hLimPer hw (ha.mono fun t ht=>ht.1.periodic)
  have hvμ:‖cycleMultiplier d r v N‖=1:=
    tendsto_nhds_unique ((continuous_cycleMultiplier_joint d N).norm.continuousAt.tendsto.comp (hC.prodMk_nhds hv)) hμ
  have hwμ:‖cycleMultiplier d r w N‖≤1:=
    le_of_tendsto ((continuous_cycleMultiplier_joint d N).norm.continuousAt.tendsto.comp (hC.prodMk_nhds hw))
      (ha.mono fun t ht=>ht.2.le)
  have hbμ:‖cycleMultiplier d r b p‖=1:=Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one (by omega)
  obtain ⟨j,hj⟩:=nonrepelling_periodic_iterates_same_orbit hd hb.periodic hvN hbμ.le hvμ.le
  have hvp:ExactPeriodicPoint d r v p:=hj ▸ exact_periodic_shift hb j
  have hvpμ:cycleMultiplier d r v p=cycleMultiplier d r b p:=by rw [←hj,cycleMultiplier_periodic_shift hb.periodic]
  obtain ⟨i,hi⟩:=nonrepelling_periodic_iterates_same_orbit hd hwN hvN hwμ hvμ.le
  let a':ι→ℂ:=fun t=>orbitPoint d (C t) (a t) i
  have ha'T:Tendsto a' 𝒰 (𝓝 v):=
    hi ▸ (continuous_orbitPoint_joint d i).continuousAt.tendsto.comp (hC.prodMk_nhds hw)
  have ha':∀ᶠ t in 𝒰,ExactPeriodicPoint d (C t) (a' t) N∧‖cycleMultiplier d (C t) (a' t) N‖<1:=by
    filter_upwards [ha] with t ht
    refine ⟨exact_periodic_shift ht.1 i,?_⟩
    dsimp [a']
    rw [cycleMultiplier_periodic_shift ht.1.periodic]
    exact ht.2
  obtain ⟨γ,hγ0,hγ,hfix,V,hV,hCount⟩:=actual_satellite_local_nonparent_count hd hk hvp (hvpμ.symm ▸ hPrim)
  let X:ι→Fin (k+1)→ℂ:=fun t j=>if j.val<k then orbitPoint d (C t) (a' t) (p*j.val) else z t
  have hVT:∀j:Fin (k+1),Tendsto (fun t=>X t j) 𝒰 (𝓝 v):=by
    intro j
    by_cases hj:j.val<k
    · have hTv:Tendsto (fun t=>orbitPoint d (C t) (a' t) (p*j.val)) 𝒰
          (𝓝 (orbitPoint d r v (p*j.val))):=
        (continuous_orbitPoint_joint d (p*j.val)).continuousAt.tendsto.comp (hC.prodMk_nhds ha'T)
      have hEq:orbitPoint d r v (p*j.val)=v:=(show IsPeriodicPt (criticalIter d r) p v from hvp.periodic.2).mul_const _
      simpa [X,hj,hEq] using hTv
    · simpa [X,hj] using hv
  have hEV:∀ᶠ t in 𝒰,∀j:Fin (k+1),(C t,X t j)∈V:=
    Filter.eventually_all.2 (fun j=>(hC.prodMk_nhds (hVT j)).eventually hV)
  obtain ⟨t,⟨⟨ht,hz'⟩,ha''⟩,hγF⟩:=(((hEV.and hz).and ha').and (hC.eventually hfix)).exists
  have hXP:∀j:Fin (k+1),ExactPeriodicPoint d (C t) (X t j) N:=by
    intro j
    by_cases hj:j.val<k
    · simpa [X,hj] using exact_periodic_shift ha''.1 (p*j.val)
    · simpa [X,hj] using hz'.1
  have hXne:∀j:Fin (k+1),X t j≠γ (C t):=by
    intro j he
    have hper:orbitPoint d (C t) (X t j) p=X t j:=by rwa [he]
    have hdvd:Function.minimalPeriod (criticalIter d (C t)) (X t j)∣p:=
      (show IsPeriodicPt (criticalIter d (C t)) p (X t j) from hper).minimalPeriod_dvd
    rw [(hXP j).2] at hdvd
    exact (not_le_of_gt hpN) (Nat.le_of_dvd hb.1 hdvd)
  have hInj:Injective (X t):=by
    intro j l hEq
    by_cases hj:j.val<k
    · by_cases hl:l.val<k
      · have hjN:p*j.val<Function.minimalPeriod (criticalIter d (C t)) (a' t):=by
          rw [ha''.1.2];exact Nat.mul_lt_mul_of_pos_left hj hb.1
        have hlN:p*l.val<Function.minimalPeriod (criticalIter d (C t)) (a' t):=by
          rw [ha''.1.2];exact Nat.mul_lt_mul_of_pos_left hl hb.1
        have he:orbitPoint d (C t) (a' t) (p*j.val)=orbitPoint d (C t) (a' t) (p*l.val):=by
          simpa [X,hj,hl] using hEq
        have hNat:= (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hjN hlN).1 he
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hb.1 hNat)
      · have he:orbitPoint d (C t) (a' t) (p*j.val)=z t:=by simpa [X,hj,hl] using hEq
        have hμEq:cycleMultiplier d (C t) (z t) N=cycleMultiplier d (C t) (a' t) N:=by
          rw [←he,cycleMultiplier_periodic_shift ha''.1.periodic]
        have hContr:=hz'.2
        rw [hμEq] at hContr
        exact (not_le_of_gt ha''.2 hContr).elim
    · by_cases hl:l.val<k
      · have he:orbitPoint d (C t) (a' t) (p*l.val)=z t:=by simpa [X,hj,hl] using hEq.symm
        have hμEq:cycleMultiplier d (C t) (z t) N=cycleMultiplier d (C t) (a' t) N:=by rw [←he,cycleMultiplier_periodic_shift ha''.1.periodic]
        have hContr:=hz'.2
        rw [hμEq] at hContr
        exact (not_le_of_gt ha''.2 hContr).elim
      · exact Fin.ext (by omega)
  exact hCount (C t) (X t) (fun j=>⟨ht j,hXne j,(hXP j).periodic.2⟩) hInj


/-- Actual satellite center necessarily has touching closed phase
disks. Otherwise its actual primitive divider supplies a repelling
second child-period orbit which cannot approach the true attachment
by the complete local graph. This proves the contact premise used by
the center parent-mark and cyclic orientation theorems. -/
theorem actual_satellite_center_has_contact {d p k:ℕ} (hd:2≤d) (hk:2≤k)
    (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c)
    {c r b:ℂ} (hc:IsCenter d c (p*k))
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d r b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k):
    (phaseContacts d c (p*k) 0).Nonempty:=by
  classical
  rcases center_phase_dichotomy hd hc with hDis|hTouch
  · exfalso
    let N:=p*k
    have hN:2≤N:=by dsimp [N];have hp:=hb.1;nlinarith
    have hNp:0<N:=by omega
    obtain ⟨M⟩:=actual_marked_coordinates hd hc
    obtain ⟨q,hq,hqp,hqRep,A,B,hAB,hB1,hA,hB,hne,hAP,hBP,hAM,hBM⟩:=
      actual_primitive_ray_divider hd hc M (by simpa [phaseFatou,U,Z,orbitPoint] using hDis) hN
    have hqFr:q∈frontier (fatouComponent d c c):=by
      change q∈frontier (fatouComponent d c (orbitPoint d c 0 1)) at hq
      simpa [orbitPoint,criticalIter,zero_pow (show d≠0 by omega)] using hq
    obtain ⟨r',hr'Closure,hr'P,C,z,hC0,hz0,hC,hz,hH,hZP,hEnd,hCne,hμ⟩:=
      actual_center_boundary_mark_radial_path hd hc hN hqFr hqp.periodic.2 hqRep
    have hRep:1<‖cycleMultiplier d (C 0) (z 0) N‖:=by rw [hC0,hz0];exact hqRep
    have hα:A∈landingAngles d hd (C 0) (z 0):=by rw [hC0,hz0];exact hA
    have hβ:B∈landingAngles d hd (C 0) (z 0):=by rw [hC0,hz0];exact hB
    obtain ⟨hPar,u,v,huv,hu,hv⟩:=
      neutral_contact_radial_limit_has_two_periodic_rays hd E hE hC hz hH hZP hNp
        hRep hα hβ hne hAP hEnd hCne hμ
    have hbN:PeriodicPointOfPeriod d r b N:=⟨hNp,
      (show IsPeriodicPt (criticalIter d r) p b from hb.periodic.2).mul_const k⟩
    have hbμ:cycleMultiplier d r b N=1:=by dsimp [N];rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
    have hrR:=satellite_parabolic_has_two_parameter_rays hd hk E hE hb hPrim
    have he:r'=r:=actual_two_ray_boundary_unique hd hNp E hE hc (by omega:1<N)
      hr'Closure hr hPar ⟨b,hbN,hbμ⟩ ⟨u,v,huv,hu,hv⟩ hrR
    have hCend:Tendsto C (𝓝[<](1:ℝ)) (𝓝 r):=he ▸ hEnd
    have h0:(0:ℝ)∈Ico 0 1:=by norm_num
    have hcAt:c∈attractingPeriodLocus d N:=⟨0,hc,by rw [hc.multiplier_zero hd,norm_zero];norm_num⟩
    have hcH:c∈hyperbolicLocus d:=hc.hasAttractingCycle hd
    let H:=connectedComponentIn (hyperbolicLocus d) c
    have hCI:IsPreconnected (C '' Ico 0 1):=isPreconnected_Ico.image C hC
    have hCS:C '' Ico 0 1⊆hyperbolicLocus d:=by rintro _ ⟨t,ht,rfl⟩;exact hH t ht
    have hCH:∀t∈Ico (0:ℝ) 1,C t∈H:=by
      intro t ht
      have hcI:c∈C '' Ico 0 1:=⟨0,h0,hC0⟩
      exact hCI.subset_connectedComponentIn hcI hCS (mem_image_of_mem C ht)
    have hAt:H⊆attractingPeriodLocus d N:=attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hcH) hcAt
    have hExact:∀t∈Ico (0:ℝ) 1,ExactPeriodicPoint d (C t) (z t) N:=by
      intro t ht
      let m:=minimalPeriod (criticalIter d (C t)) (z t)
      have hm:ExactPeriodicPoint d (C t) (z t) m:=periodicPoint_minimalPeriod ⟨hNp,hZP t ht⟩
      have hmD:m∣N:=(show IsPeriodicPt (criticalIter d (C t)) N (z t) from hZP t ht).minimalPeriod_dvd
      have hP0:=hyperbolic_path_return_persists hd hNp hC hz hH hZP ht hm.periodic.2 0 h0
      rw [hC0,hz0] at hP0
      have hND:N∣m:=by
        have h:Function.minimalPeriod (criticalIter d c) q∣m:=(show IsPeriodicPt (criticalIter d c) m q from hP0).minimalPeriod_dvd
        rwa [hqp.2] at h
      exact Nat.dvd_antisymm hmD hND ▸ hm
    have hRay:=actual_two_rays_continue_along_hyperbolic_radial_path hd E hE hC hz hH hZP
      (norm_phaseAngle A) (norm_phaseAngle B) hNp hAP hBP hα hβ
    have hRep':∀t∈Ico (0:ℝ) 1,1≤‖cycleMultiplier d (C t) (z t) N‖:=by
      intro t ht
      by_contra! hh
      have hJulia:=landing_mem_boundary hd (globalChart d hd) (attracting_mem_multibrotSet hd (hH t ht))
        (norm_phaseAngle A) (hRay t ht).1
      have hInt:=attracting_point_interior_filled hd (hExact t ht).periodic hh
      exact Set.disjoint_left.mp disjoint_interior_frontier hInt hJulia
    have hAs:∀t∈Ico (0:ℝ) 1,∃ a:ℂ,ExactPeriodicPoint d (C t) a N∧‖cycleMultiplier d (C t) a N‖<1:=
      fun t ht=>hAt (hCH t ht)
    choose a ha using hAs
    let a':ℝ→ℂ:=fun t=>if ht:t∈Ico (0:ℝ) 1 then a t ht else 0
    let 𝒰:Ultrafilter ℝ:=Ultrafilter.of (𝓝[<](1:ℝ))
    have h𝒰:(𝒰:Filter ℝ)≤𝓝[<](1:ℝ):=Ultrafilter.of_le _
    have hev:∀ᶠ t in 𝒰,t∈Ico (0:ℝ) 1:=
      (show ∀ᶠ t:ℝ in 𝓝[<](1:ℝ),t∈Ico 0 1 from Ico_mem_nhdsLT zero_lt_one).filter_mono h𝒰
    have hza:∀ᶠ t in 𝒰,ExactPeriodicPoint d (C t) (z t) N∧1≤‖cycleMultiplier d (C t) (z t) N‖:=
      hev.mono fun t ht=>⟨hExact t ht,hRep' t ht⟩
    have haa:∀ᶠ t in 𝒰,ExactPeriodicPoint d (C t) (a' t) N∧‖cycleMultiplier d (C t) (a' t) N‖<1:=by
      filter_upwards [hev] with t ht
      simpa only [a',dite_eq_left ht] using ha t ht
    exact actual_satellite_no_second_child_neutral_limit hd hk hb hPrim 𝒰
      (hCend.mono_left h𝒰) hza (hμ.mono_left h𝒰) haa
  · exact hTouch

end GeneralMultibrot.ActualSatelliteNoSecondChildLimit
