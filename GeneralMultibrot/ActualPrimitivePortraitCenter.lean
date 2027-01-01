/- Actual primitive physical center of a given genuine period-p characteristic wake. Preserve the shared-boundary-contact alternative in the existing verified center construction, so full physical period p forces the disjoint primitive phase model. -/
module
public import GeneralMultibrot.ActualSatellitePortraitWakeRoot
public import GeneralMultibrot.ActualCanonicalDividerRootLimit
public import GeneralMultibrot.CenterContactClassification
public import GeneralMultibrot.ActualSatelliteCenterNarrowMembership
public import GeneralMultibrot.ActualFixedSectorComplements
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
open GeneralMultibrot.CenterContactClassification GeneralMultibrot.ActualSatellitePortraitWakeRoot
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.CenterUniformExpansion
open GeneralMultibrot.CenterDynamicalLC GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterInternalFixedMarks
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualSatelliteCenterNarrowMembership
open GeneralMultibrot.UnboundedActualRotatedBasedReturn GeneralMultibrot.ActualHybridRegularLift
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.UnboundedActualCenterWind
namespace GeneralMultibrot.ActualPrimitivePortraitCenter
set_option maxHeartbeats 2000000

theorem actual_center_multiray_mark_keep_primitive {d n:ℕ}(hd:2≤d){a:ℂ}
    (ha:IsCenter d a n)(hn:2≤n):
    ∃ y∈frontier (fatouComponent d a a),
      orbitPoint d a y n=y∧1<‖cycleMultiplier d a y n‖∧
      (Function.minimalPeriod (criticalIter d a) y=n→∀i<n,∀j<n,i≠j→Disjoint (closure (phaseFatou d a i)) (closure (phaseFatou d a j)))∧
    ∃ A B:ℝ,A∈landingAngles d hd a y∧B∈landingAngles d hd a y∧phaseAngle A≠phaseAngle B∧
        (phaseAngle A)^(d^n)=phaseAngle A := by
  rcases center_phase_dichotomy hd ha with hDisj|hContact
  · obtain ⟨M⟩:=actual_marked_coordinates hd ha
    obtain ⟨y,hy,hyP,hyRep,A,B,_,_,hA,hB,hne,hAP,_⟩:=
      actual_primitive_ray_divider hd ha M (by simpa [phaseFatou,U,Z,orbitPoint] using hDisj) hn
    have hyFr:y∈frontier (fatouComponent d a a):=by
      change y∈frontier (fatouComponent d a (orbitPoint d a 0 1)) at hy
      simpa [orbitPoint,criticalIter,zero_pow (show d≠0 by omega)] using hy
    exact ⟨y,hyFr,hyP.periodic.2,hyRep,fun _=>hDisj,A,B,hA,hB,hne,hAP⟩
  · obtain ⟨q,g,hg,hgsmall,_,_,hQ,_⟩:=actual_center_contact_classification hd ha hContact
    obtain ⟨y,hy⟩:=hContact
    let z:=criticalIter d a y
    have hz:z∈phaseContacts d a n 1:=(phase_contacts_step_bijective hd ha 0).mapsTo hy
    obtain ⟨hzFr,hzFix,hzRep,A,B,_,_,hA,hB,hne,hAP,_⟩:=actual_shared_center_boundary_rays hd ha hn hz
    have hzEq:z=orbitPoint d a q 1:=mem_singleton_iff.1 (hQ 1 ▸ hz)
    have hzEx:ExactPeriodicPoint d a z g:=hzEq.symm ▸ exact_periodic_shift hg 1
    refine ⟨z,hzFr,hzFix,hzRep,?_,A,B,hA,hB,hne,hAP⟩
    intro he
    exact False.elim (hgsmall.ne (hzEx.2.symm.trans he))

theorem actual_center_short_wake_data_with_primitive {d n:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){a:ℂ}(ha:IsCenter d a n)(hn:2≤n):
    ∃ D:CenterWakeData hd E a n,
      (D.g=n→∀i<n,∀j<n,i≠j→Disjoint (closure (phaseFatou d a i)) (closure (phaseFatou d a j))) ∧
      D.y∈frontier (fatouComponent d a a)∧a∈gapSector hd a D.y D.A D.B∧
      (∃ i:ℕ,D.y=orbitPoint d (D.C 0) (D.Z 0) i):=by
  obtain ⟨w,hwF,hwP,hwRep,hPrimitive,A,B,hA,hB,hne,hAP⟩:=actual_center_multiray_mark_keep_primitive hd ha hn
  obtain ⟨r,hr,hrP,C,Z,hC0,hZ0,hC,hZ,hHyp,hFix,hEnd,hNe,hNorm⟩:=
    actual_center_boundary_mark_radial_path hd ha hn hwF hwP hwRep
  have hRep:1<‖cycleMultiplier d (C 0) (Z 0) n‖:=by rw [hC0,hZ0];exact hwRep
  have hAL:A∈landingAngles d hd (C 0) (Z 0):=by rw [hC0,hZ0];exact hA
  have hBL:B∈landingAngles d hd (C 0) (Z 0):=by rw [hC0,hZ0];exact hB
  obtain ⟨hPar,m,hm,hmd,P,Q,hPQ,hQ1,hPne,hPP,hQP,_,hPL,hQL,hInside,y,hy,hP,hQ,hMin,hOrbit,hDyn,hOut⟩:=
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
  have hPa:P∈landingAngles d hd a y:=hC0 ▸ hP
  have hQa:Q∈landingAngles d hd a y:=hC0 ▸ hQ
  have hPLand:Tendsto (fun u=>physicalStrip hd a (u,P)) (𝓝[>]0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hPa
  have hQLand:Tendsto (fun u=>physicalStrip hd a (u,Q)) (𝓝[>]0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hQa
  let L:=actualClosedRay hd a P y∪actualClosedRay hd a Q y
  let V:=gapSector hd a y P Q
  have hLine:=actual_closed_pair_line hd ha.mem_multibrotSet hPLand hQLand
  have hVA:a∈V:=by simpa [V,gapSector,hC0] using hDyn
  have hYJ:y∈frontier (filledJuliaSet d a):=landing_mem_boundary hd (globalChart d hd) ha.mem_multibrotSet (norm_phaseAngle P) hPa
  obtain ⟨_,hPO,_⟩:=center_finite_interiority hd ha
  have haI:a∈interior (filledJuliaSet d a):=by
    have h:=hPO 1
    simpa only [criticalOrbit_one_of_pos (show 0<d by omega)] using h
  let W:=fatouComponent d a a
  have haW:a∈W:=mem_connectedComponentIn haI
  have hWsub:W⊆Lᶜ:=by
    intro z hz hzL
    have hzI:z∈interior (filledJuliaSet d a):=connectedComponentIn_subset _ _ hz
    have hzq:z∈({y}:Set ℂ):=hLine.2 ▸ (⟨interior_subset hzI,hzL⟩:z∈filledJuliaSet d a∩L)
    exact hYJ.2 ((mem_singleton_iff.1 hzq) ▸ hzI)
  have hWV:W⊆V:=by
    change W⊆connectedComponentIn Lᶜ (physicalStrip hd a (1,(P+Q)/2))
    rw [connectedComponentIn_eq hVA]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn haW hWsub
  have hwVcl:w∈closure V:=closure_mono hWV hwF.1
  obtain ⟨i,hi⟩:=hOrbit
  have hi':y=orbitPoint d a w i:=by simpa only [hC0,hZ0] using hi
  have hWP:PeriodicPointOfPeriod d a w n:=⟨by omega,hwP⟩
  let j:=i%n
  have hj:j<n:=Nat.mod_lt _ (by omega)
  have hyj:y=orbitPoint d a w j:=by rw [hi',orbitPoint_mod_period hWP]
  have hwBack:w=orbitPoint d a y (n-j):=by
    symm
    rw [hyj,←orbitPoint_add,Nat.sub_add_cancel hj.le,hwP]
  have hwNo:w∉V:=by rw [hwBack];simpa [V,gapSector,hC0] using hOut (n-j)
  have hwL:w∈L:=(CutTopology.closure_comp hLine.1 _ hwVcl).resolve_left hwNo
  have hwK:w∈filledJuliaSet d a:=closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd a) hwF.1
  have hwY:w=y:=mem_singleton_iff.1 (hLine.2 ▸ (⟨hwK,hwL⟩:w∈filledJuliaSet d a∩L))
  have hyFr:y∈frontier (fatouComponent d a a):=hwY ▸ hwF
  let g:=minimalPeriod (criticalIter d (C 0)) (Z 0)
  have hg0:ExactPeriodicPoint d (C 0) (Z 0) g:=periodicPoint_minimalPeriod ⟨by omega,hFix _ h0⟩
  have hy':ExactPeriodicPoint d a y g:=hC0 ▸ hy
  refine ⟨⟨r,P,Q,y,g,C,Z,hr,hPar,hPQ,hQ1,hHalf,⟨norm_phaseAngle P,⟨m,hm,hPP⟩,hPL⟩,
    ⟨norm_phaseAngle Q,⟨m,hm,hQP⟩,hQL⟩,hC0 ▸ hInside,hy',hC0 ▸ hP,hC0 ▸ hQ,
    hC0,hg0,hC,hZ,hHyp,hFix,hEnd,hNorm⟩,?_,hyFr,hVA,⟨i,hi⟩⟩
  intro he
  exact hPrimitive (by simpa [g,hC0,hZ0] using he)


theorem actual_supplied_short_wake_center_with_primitive {d n:ℕ}(hd:2≤d)(hn:2≤n)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a r:ℂ}(ha:IsCenter d a n)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hPar:r∈parabolicReturnParameters d n)
    {A B:ℝ}(hAB:A<B)(hShort:B-A<1/2)
    (hA:PeriodicLanded E r (phaseAngle A))(hB:PeriodicLanded E r (phaseAngle B)):
    ∃ D:CenterWakeData hd E a n,(D.g=n→∀i<n,∀j<n,i≠j→Disjoint (closure (phaseFatou d a i)) (closure (phaseFatou d a j)))∧D.r=r∧phaseAngle D.A=phaseAngle A∧phaseAngle D.B=phaseAngle B∧
      D.y∈frontier (fatouComponent d a a)∧a∈gapSector hd a D.y A B∧
      A∈landingAngles d hd a D.y∧B∈landingAngles d hd a D.y∧
      a∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2)):=by
  obtain ⟨D,hPrim,hFr,hDyn,_⟩:=actual_center_short_wake_data_with_primitive hd E hE ha hn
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
  have hDyn':a∈gapSector hd a D.y A B:=by rwa [hkA,hkB,gapSector_int_shift] at hDyn
  exact ⟨D,hPrim,he,hPA,hPB,hFr,hDyn',hAL,hBL,hSide⟩


/-- The actual own-center critical basin lies in the genuine narrow
survivor puzzle whenever its divider is on the basin's boundary and
the sector contains the critical value. No contact assumption is used. -/
theorem actual_center_basin_narrow_survival {d n:ℕ}(hd:2≤d)(hn:2≤n)
    {c y:ℂ}(hc:IsCenter d c n){A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hyP:ExactPeriodicPoint d c y n)
    (hyF:y∈frontier (fatouComponent d c c))(hcU:c∈gapSector hd c y A B):
    ∀ k:ℕ,criticalOrbit d c (n*k+1)∈narrowPuzzle hd c n A B:=by
  let K:=filledJuliaSet d c
  let L:=actualClosedRay hd c A y∪actualClosedRay hd c B y
  let U:=gapSector hd c y A B
  let W:=fatouComponent d c c
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hLine:=actual_closed_pair_line hd hc.mem_multibrotSet hAL hBL
  have hYJ:y∈frontier K:=landing_mem_boundary hd (globalChart d hd) hc.mem_multibrotSet (norm_phaseAngle A) hA
  obtain ⟨_,hPO,_⟩:=center_finite_interiority hd hc
  have hcI:c∈interior K:=by
    have h:=hPO 1
    simpa [K,criticalOrbit_one_of_pos (show 0<d by omega)] using h
  have hcW:c∈W:=mem_connectedComponentIn hcI
  have hWsub:W⊆Lᶜ:=by
    intro z hz hzL
    have hzI:z∈interior K:=connectedComponentIn_subset _ _ hz
    have hzq:z∈({y}:Set ℂ):=hLine.2 ▸ (⟨interior_subset hzI,hzL⟩:z∈K∩L)
    exact hYJ.2 ((mem_singleton_iff.1 hzq) ▸ hzI)
  have hWU:W⊆U:=by
    change W⊆connectedComponentIn Lᶜ (physicalStrip hd c (1,(A+B)/2))
    rw [connectedComponentIn_eq hcU]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hcW hWsub
  obtain ⟨G⟩:=actual_marked_phase_family hd hc
  obtain ⟨C,hC⟩:=G.chart 1 (by omega)
  have hWphase:phaseFatou d c 1=W:=by
    change fatouComponent d c ((criticalIter d c)^[1] 0)=fatouComponent d c c
    rw [iterate_one,criticalIter_zero (by omega:d>0) c]
  have hyCl:y∈closure (phaseFatou d c 1):=by rw [hWphase];exact hyF.1
  obtain ⟨ω,hω,hωy⟩:=C.bijClosed.surjOn hyCl
  have hωN:‖ω‖=1:=by
    have hle:=mem_closedBall_zero_iff.mp hω
    by_contra hne
    have hlt:‖ω‖<1:=lt_of_le_of_ne hle hne
    have hyI:y∈phaseFatou d c 1:=by rw [←hωy];exact C.bijInner.mapsTo (mem_ball_zero_iff.mpr hlt)
    exact hYJ.2 (connectedComponentIn_subset _ _ hyI)
  have hωFix:ω^d=ω:=by
    apply C.bijClosed.injOn (mem_closedBall_zero_iff.mpr (by rw [norm_pow,hωN,one_pow])) hω
    rw [←hC,←actual_marked_phase_return hc.periodic.1 G 1 (by omega) ω hω,hC,hωy]
    exact hyP.periodic.2
  let G':=rotated_family G hωN hωFix
  have hGq:G'.H 1 1=y:=by change G.H 1 (ω*1)=y;rw [mul_one,hC,hωy]
  obtain ⟨C',hC'⟩:=G'.chart 1 (by omega)
  have hIn:G'.H 1 '' ball 0 1⊆sectorBelow hd c A B 1 y:=by
    rw [hC',C'.bijInner.image_eq]
    change phaseFatou d c 1⊆sectorBelow hd c A B 1 y
    rw [hWphase]
    intro z hz
    refine ⟨hWU hz,?_⟩
    change greenPotential d c z<1
    rw [greenPotential_zero_of_mem_filled hd (interior_subset (connectedComponentIn_subset _ _ hz))]
    exact one_pos
  have hRep:=center_periodic_julia_repelling hd hc hYJ hyP
  have hReg:y∉criticalValueSet d c n:=not_mem_criticalValueSet_iff.2
    (fun k _ _=> (center_critical_orbit_avoids_regular_periodic hd hc hyP.periodic (norm_pos_iff.1 (zero_lt_one.trans hRep)) k).symm)
  exact actual_center_marked_basin_narrow_mem hd hc hn G' hGq hAB hB1 hA hB hAP hReg hIn

/-- A genuine primitive two-ray wake, whose characteristic dynamical
mark has the full absolute period p, has an actual center with globally
disjoint phase closures. No tuning map is assumed. -/
theorem actual_primitive_portrait_parameter_center {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a r x:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (haNo:a∉parabolicReturnParameters d p)
    {A B:ℝ}(hAB:A<B)(hShort:B-A<1/2)
    (hAx:A∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hAM : ∀ j : ℕ, 0 < j → (phaseAngle A)^(d^j)=phaseAngle A → p≤j)
    (hPar:r∈parabolicReturnParameters d p)
    (hAL:PeriodicLanded E r (phaseAngle A))(hBL:PeriodicLanded E r (phaseAngle B))
    (hInside:a∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
      (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B)):
    ∃ b:ℂ,IsCenter d b p∧r∈closure (connectedComponentIn (hyperbolicLocus d) b)∧
      (∀i<p,∀j<p,i≠j→Disjoint (closure (phaseFatou d b i)) (closure (phaseFatou d b j)))∧
      b∈actualNarrowCopy hd E p A B r∧
      ∃ D:CenterWakeData hd E b p,D.r=r∧D.g=p∧
        phaseAngle D.A=phaseAngle A∧phaseAngle D.B=phaseAngle B∧
        A∈landingAngles d hd b D.y∧B∈landingAngles d hd b D.y∧
        b∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
          (parameterStrip E (1,(A+B)/2)):=by
  have hp0:0<p:=by omega
  obtain ⟨s,l,hs,hl,hN,z,hz,hPrim⟩:=actual_typed_ray_root hd hp0 E hE hPar hAL hAP hAM
  obtain ⟨b,hb,hrb⟩:=actual_center_at_typed_ray_root hd hl hz hPrim
  rw [hN] at hb
  obtain ⟨D,hDis,hDr,hDA,hDB,hFr,hDyn,hDbA,hDbB,hbInside⟩:=actual_supplied_short_wake_center_with_primitive hd hp E hE hb hrb hPar hAB hShort hAL hBL
  have hbNo:b∉parabolicReturnParameters d p:=hyperbolic_not_parabolicReturn hd (hb.hasAttractingCycle hd)
  have hDG:p=D.g:=actual_wake_landing_exact_period_same hd hp0 E hE hAP hAL.2.2 hBL.2.2 hW ha
    (attracting_mem_multibrotSet hd (hb.hasAttractingCycle hd)) ⟨hInside,haNo⟩ ⟨hbInside,hbNo⟩ hx D.hy hAx hDbA
  have hyP:ExactPeriodicPoint d b D.y p:=⟨by omega,D.hy.2.trans hDG.symm⟩
  have hMem:=actual_center_basin_narrow_survival hd hp hb hAB (by linarith) hDbA hDbB hAP hyP hFr hDyn
  exact ⟨b,hb,hrb,hDis hDG.symm,⟨hb.mem_multibrotSet,Or.inr ⟨hbInside,fun k=>subset_closure (hMem k)⟩⟩,D,hDr,hDG.symm,hDA,hDB,hDbA,hDbB,hbInside⟩

end GeneralMultibrot.ActualPrimitivePortraitCenter
