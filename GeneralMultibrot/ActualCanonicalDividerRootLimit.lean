/- Actual supplied characteristic center data retains the phase shift
connecting its chosen characteristic mark to the genuine radial path.
This is needed to calibrate the canonical older multiplier at the root. -/
module
public import GeneralMultibrot.ActualShortWakeCenterMatching
public import GeneralMultibrot.ActualWakePeriodicBoundaryLimit
public import GeneralMultibrot.ActualWakeHyperbolicSupport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualCenterRayWitness GeneralMultibrot.ActualRootDoubleRayUnique
open GeneralMultibrot.ParabolicParameterPhaseExact GeneralMultibrot.UnboundedActualCharacteristicMinWakeFull
open GeneralMultibrot.CenterMarkedCoordinates GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterPrimitiveRayDivider
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactDichotomy
open GeneralMultibrot.SatelliteCenterBoundaryRays GeneralMultibrot.CenterBoundaryMarkRadialPath
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualPeriodicParameterLanding
noncomputable section
open GeneralMultibrot.ActualCharacteristicCenterRealization
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualRootDoubleRayUnique GeneralMultibrot.ActualCenterRayWitness

open GeneralMultibrot.ActualCharacteristicCenterRealization GeneralMultibrot.ActualShortWakeCenterMatching
open GeneralMultibrot.ActualWakeConnectedApproach GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.ActualWakeRepellingGap GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualCanonicalDividerRootLimit
set_option maxHeartbeats 2000000

theorem actual_center_short_wake_data_with_shift {d n:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){a:ℂ}(ha:IsCenter d a n)(hn:2≤n):
    ∃ D:CenterWakeData hd E a n,∃ i:ℕ,D.y=orbitPoint d (D.C 0) (D.Z 0) i:=by
  obtain ⟨w,hwF,hwP,hwRep,A,B,hA,hB,hne,hAP⟩:=actual_center_multiray_mark hd ha hn
  obtain ⟨r,hr,hrP,C,Z,hC0,hZ0,hC,hZ,hHyp,hFix,hEnd,hNe,hNorm⟩:=
    actual_center_boundary_mark_radial_path hd ha hn hwF hwP hwRep
  have hRep:1<‖cycleMultiplier d (C 0) (Z 0) n‖:=by rw [hC0,hZ0];exact hwRep
  have hAL:A∈landingAngles d hd (C 0) (Z 0):=by rw [hC0,hZ0];exact hA
  have hBL:B∈landingAngles d hd (C 0) (Z 0):=by rw [hC0,hZ0];exact hB
  obtain ⟨hPar,m,hm,hmd,P,Q,hPQ,hQ1,hPne,hPP,hQP,_,hPL,hQL,hInside,y,hy,hP,hQ,hMin,hOrbit,_,_⟩:=
    neutral_contact_radial_limit_has_characteristic_full_wake hd E hE hC hZ hHyp hFix (by omega) hRep hAL hBL hne hAP hEnd hNe hNorm
  have h0:(0:ℝ)∈Ico 0 1:=by norm_num
  have hYM:y≠0:=by
    intro he
    have hyL:=landing_mem_boundary hd (globalChart d hd) (attracting_mem_multibrotSet hd (hHyp _ h0)) (norm_phaseAngle P) hP
    have h0I:(0:ℂ)∈interior (filledJuliaSet d (C 0)):=by
      rw [hC0]
      exact attracting_point_interior_filled hd ha.periodic (by rw [ha.multiplier_zero hd,norm_zero];norm_num)
    exact disjoint_left.1 disjoint_interior_frontier h0I (he ▸ hyL)
  have hWidth:=shortest_actual_gap_lt_inv_degree hd (attracting_mem_multibrotSet hd (hHyp _ h0)) hYM hPQ hQ1 hP hQ
    (fun s t hs ht hst ht1=>by simpa using hMin 0 s t hs ht hst ht1)
  have hHalf:Q-P<1/2:=hWidth.trans_le (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
  let g:=minimalPeriod (criticalIter d (C 0)) (Z 0)
  have hg0:ExactPeriodicPoint d (C 0) (Z 0) g:=periodicPoint_minimalPeriod ⟨by omega,hFix _ h0⟩
  have hy':ExactPeriodicPoint d a y g:=hC0 ▸ hy
  refine ⟨⟨r,P,Q,y,g,C,Z,hr,hPar,hPQ,hQ1,hHalf,⟨norm_phaseAngle P,⟨m,hm,hPP⟩,hPL⟩,
    ⟨norm_phaseAngle Q,⟨m,hm,hQP⟩,hQL⟩,hC0 ▸ hInside,hy',hC0 ▸ hP,hC0 ▸ hQ,
    hC0,hg0,hC,hZ,hHyp,hFix,hEnd,hNorm⟩,hOrbit⟩


theorem actual_supplied_short_wake_center_with_shift {d n:ℕ}(hd:2≤d)(hn:2≤n)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a r:ℂ}(ha:IsCenter d a n)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hPar:r∈parabolicReturnParameters d n)
    {A B:ℝ}(hAB:A<B)(hShort:B-A<1/2)
    (hA:PeriodicLanded E r (phaseAngle A))(hB:PeriodicLanded E r (phaseAngle B)):
    ∃ D:CenterWakeData hd E a n,D.r=r∧phaseAngle D.A=phaseAngle A∧phaseAngle D.B=phaseAngle B∧
      A∈landingAngles d hd a D.y∧B∈landingAngles d hd a D.y∧
      a∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2))∧
      (∃ i:ℕ,D.y=orbitPoint d (D.C 0) (D.Z 0) i):=by
  obtain ⟨D,hShift⟩:=actual_center_short_wake_data_with_shift hd E hE ha hn
  have he:D.r=r:=actual_two_ray_boundary_unique hd (by omega:0<n) E hE ha (by omega:1<n) D.hr hr D.hPar hPar
    ⟨phaseAngle D.A,phaseAngle D.B,phaseAngle_ne_of_strict_turn D.hAB D.hB1,D.hLA,D.hLB⟩
    ⟨phaseAngle A,phaseAngle B,phaseAngle_ne_of_strict_turn hAB (by linarith),hA,hB⟩
  obtain ⟨⟨k,hkA,hkB⟩,hW⟩:=actual_equal_short_wake hd (by omega:0<n) E hE hPar hAB hShort D.hAB D.hShort hA hB
    (he ▸ D.hLA) (he ▸ D.hLB)
  have hPA:phaseAngle D.A=phaseAngle A:=by rw [hkA,phaseAngle_add_int]
  have hPB:phaseAngle D.B=phaseAngle B:=by rw [hkB,phaseAngle_add_int]
  have hAL:A∈landingAngles d hd a D.y:=by
    change Tendsto (rayPt (fun (v : ℂ × ℂ) => globalChi d hd v.1 v.2) a (phaseAngle A)) (𝓝[>] 0) (𝓝 D.y)
    rw [←hPA]
    exact D.hA
  have hBL:B∈landingAngles d hd a D.y:=by
    change Tendsto (rayPt (fun (v : ℂ × ℂ) => globalChi d hd v.1 v.2) a (phaseAngle B)) (𝓝[>] 0) (𝓝 D.y)
    rw [←hPB]
    exact D.hB
  have hSide:=D.hSide
  rw [he,hW] at hSide
  exact ⟨D,he,hPA,hPB,hAL,hBL,hSide,hShift⟩


/-- The true older dynamic ray mark tends to the actual parent orbit
through the whole characteristic wake at its landing. -/
theorem actual_canonical_divider_root_limit {d p q:ℕ}(hd:2≤d)(hq:2≤q)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){a r b:ℂ}
    (ha:IsCenter d a (p*q))(hr:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hb:ExactPeriodicPoint d r b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) q)
    {A B:ℝ}(hAB:A<B)(hShort:B-A<1/2)
    (hA:PeriodicLanded E r (phaseAngle A))(hB:PeriodicLanded E r (phaseAngle B))
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    {Y:ℂ→ℂ}
    (hY:ContinuousOn Y
      (connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2))\parabolicReturnParameters d (p*q)))
    (hYP:∀c∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2))\parabolicReturnParameters d (p*q),
      PeriodicPointOfPeriod d c (Y c) (p*q))
    (hYLand:∀c∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2))\parabolicReturnParameters d (p*q),
      Tendsto (actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) c (phaseAngle A) (p*q))
        (𝓝[>]0) (𝓝 (Y c))):
    let U:=connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2))
    ∃z:ℂ,ExactPeriodicPoint d r z p∧cycleMultiplier d r z p=cycleMultiplier d r b p∧
      Tendsto Y (𝓝[U] r) (𝓝 z)∧
      Tendsto (fun c=>cycleMultiplier d c (Y c) p) (𝓝[U] r) (𝓝 (cycleMultiplier d r b p)):=by
  intro U
  have hn:0<p*q:=Nat.mul_pos hb.1 (by omega)
  have hn2:2≤p*q:=by nlinarith [hb.1]
  have hrP:r∈parabolicReturnParameters d (p*q):=by
    refine ⟨b,⟨hn,(show IsPeriodicPt (criticalIter d r) p b from hb.periodic.2).mul_const q⟩,?_⟩
    rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  obtain ⟨D,hDr,hDA,hDB,hDbA,hDbB,haU,i,hi⟩:=
    actual_supplied_short_wake_center_with_shift hd hn2 E hE ha hr hrP hAB hShort hA hB
  let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
  have haU':a∈U:=haU
  have hBase:parameterStrip E (1,(A+B)/2)∉G:=connectedComponentIn_nonempty_iff.1 ⟨a,haU'⟩
  obtain ⟨k,hk,hkU⟩:=actual_ray_pair_side_half hd E hAB (by linarith) hA.2.2 hB.2.2 hBase
  have hrG:r∈G:=Or.inl ⟨0,le_rfl,by simp [completedParameterRay,ActualDynamicalSectorSeparation.extendLanding]⟩
  have hrNo:r∉U:=fun h=>(connectedComponentIn_subset _ _ h) hrG
  let S:=parabolicReturnParameters d (p*q)
  have hNear:(S\{r})ᶜ∈𝓝 r:=(parabolicReturnParameters_finite hd hn).sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨R,hR,hNearR⟩:=Metric.mem_nhds_iff.1 hNear
  have hSub:U∩ball r R⊆U\S:=by
    rintro c ⟨hc,hcR⟩
    exact ⟨hc,fun h=>hNearR hcR ⟨h,fun he=>hrNo (he ▸ hc)⟩⟩
  have hSub':k '' RouteSf.Hp∩ball r R⊆U\S:=by simpa only [hkU] using hSub
  obtain ⟨z,hz,hYlim⟩:=periodic_side_limit hd hn k hk hR (hY.mono hSub') (fun c hc=>hYP c (hSub' hc))
  have hYlim':Tendsto Y (𝓝[U] r) (𝓝 z):=by rwa [hkU] at hYlim
  let X:=fun t:ℝ=>orbitPoint d (D.C t) (D.Z t) i
  have hXc:ContinuousOn X (Ico (0:ℝ) 1):=(continuous_orbitPoint_joint d i).continuousOn.comp (D.hC.prodMk D.hZ) (mapsTo_univ _ _)
  have hX0:X 0=D.y:=hi.symm
  have hXP:∀t∈Ico (0:ℝ) 1,PeriodicPointOfPeriod d (D.C t) (X t) (p*q):=fun t ht=>(show PeriodicPointOfPeriod d (D.C t) (D.Z t) (p*q) from ⟨hn,D.hFix t ht⟩).iterate i
  have hC0:D.C 0=a:=D.hC0
  have hRay0:Tendsto (DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) (D.C 0) (phaseAngle A)) (𝓝[>]0) (𝓝 (X 0)):=by rw [hC0,hX0];exact hDbA
  have hRay:=actual_two_rays_continue_along_hyperbolic_radial_path hd E hE D.hC hXc D.hHyp
    (fun t ht=>(hXP t ht).2) (norm_phaseAngle A) (norm_phaseAngle A) hn hAP hAP hRay0 hRay0
  have hPathC:MapsTo D.C (Ico 0 1) (connectedComponentIn (hyperbolicLocus d) a):=by
    have hConn:IsPreconnected (D.C '' Ico 0 1):=isPreconnected_Ico.image _ D.hC
    have haI:a∈D.C '' Ico 0 1:=⟨0,by norm_num,D.hC0⟩
    have hSub':D.C '' Ico 0 1⊆hyperbolicLocus d:=by rintro _ ⟨t,ht,rfl⟩;exact D.hHyp t ht
    exact fun t ht=>hConn.subset_connectedComponentIn haI hSub' ⟨t,ht,rfl⟩
  have hHU:=actual_hyperbolic_component_inside_wake hd E (ha.hasAttractingCycle hd) hrP hA.2.2 hB.2.2 haU'
  have hPath:∀t∈Ico (0:ℝ) 1,D.C t∈U\S:=fun t ht=>hHU (hPathC ht)
  have hYX:∀t∈Ico (0:ℝ) 1,Y (D.C t)=X t:=by
    intro t ht
    have hh:=hYLand (D.C t) (hPath t ht)
    have hcM:=attracting_mem_multibrotSet hd (D.hHyp t ht)
    rw [show actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) (D.C t) (phaseAngle A) (p*q)=
      DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) (D.C t) (phaseAngle A) by funext s;rw [actualPeriodicRay,dite_eq_left hcM]] at hh
    exact tendsto_nhds_unique hh (hRay t ht).1
  have hCt:Tendsto D.C (𝓝[<](1:ℝ)) (𝓝 r):=hDr ▸ D.hEnd
  have hEv:∀ᶠ t : ℝ in 𝓝[<](1:ℝ),t∈Ico 0 1:=Ico_mem_nhdsLT zero_lt_one
  have hCwithin:Tendsto D.C (𝓝[<](1:ℝ)) (𝓝[U] r):=tendsto_nhdsWithin_iff.2 ⟨hCt,hEv.mono fun t ht=>(hPath t ht).1⟩
  have hXL:Tendsto X (𝓝[<](1:ℝ)) (𝓝 z):=(hYlim'.comp hCwithin).congr' (hEv.mono hYX)
  have hShift:∀ᶠ t : ℝ in 𝓝[<](1:ℝ),‖cycleMultiplier d (D.C t) (X t) (p*q)‖=‖cycleMultiplier d (D.C t) (D.Z t) (p*q)‖:=hEv.mono fun t ht=>by
    rw [show X t=orbitPoint d (D.C t) (D.Z t) i from rfl,cycleMultiplier_periodic_shift (show PeriodicPointOfPeriod d (D.C t) (D.Z t) (p*q) from ⟨hn,D.hFix t ht⟩)]
  have hzNorm:‖cycleMultiplier d r z (p*q)‖=1:=tendsto_nhds_unique
    (((continuous_cycleMultiplier_joint d (p*q)).norm.continuousAt.tendsto.comp (hCt.prodMk_nhds hXL)).congr' hShift) D.hNorm
  have hbN:=Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one (show q≠0 by omega)
  obtain ⟨j,hj⟩:=nonrepelling_periodic_iterates_same_orbit hd hb.periodic hz hbN.le hzNorm.le
  have hzE:ExactPeriodicPoint d r z p:=hj ▸ exact_periodic_shift hb j
  have hzM:cycleMultiplier d r z p=cycleMultiplier d r b p:=by rw [←hj,cycleMultiplier_periodic_shift hb.periodic]
  exact ⟨z,hzE,hzM,hYlim',hzM ▸ ((continuous_cycleMultiplier_joint d p).continuousAt.tendsto.comp ((tendsto_id'.2 nhdsWithin_le_nhds).prodMk_nhds hYlim'))⟩

end GeneralMultibrot.ActualCanonicalDividerRootLimit
