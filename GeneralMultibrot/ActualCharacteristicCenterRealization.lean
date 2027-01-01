/-
Private all-degree actual characteristic-wake center realization.
A dynamical shortest portrait cannot be silently identified with
a parameter satellite. We first construct an actual period-n
center at the ray landing, and independently obtain its own
physical characteristic pair using its genuine radial mark path.
-/
module
public import GeneralMultibrot.UnboundedActualCharacteristicMinWakeFull
public import GeneralMultibrot.ActualSatelliteNoSecondChildLimit
public import GeneralMultibrot.ParabolicParameterPhaseExact
public import GeneralMultibrot.ActualCharacteristicGapWidth
public import GeneralMultibrot.ActualCenterRayWitness

@[expose] public section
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
namespace GeneralMultibrot.ActualCharacteristicCenterRealization
set_option maxHeartbeats 2200000

/-- A genuine parabolic parameter carrying a periodic phase of
exact angular period n has a unique nonrepelling orbit of physical
minimal period s and primitive multiplier order l, with s*l=n.
This uses the actual parabolic Fatou-basin period theorem, not
a guessed physical period from the ray combinatorics. -/
theorem actual_typed_ray_root {d n:ℕ}(hd:2≤d)(hn:0<n)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){r u:ℂ}
    (hr:r∈parabolicReturnParameters d n)(hRay:PeriodicLanded E r u)
    (hU:u^(d^n)=u)(hMin:∀j:ℕ,0<j→u^(d^j)=u→n≤j):
    ∃ s l:ℕ,0<s∧0<l∧s*l=n∧∃ b:ℂ,
      ExactPeriodicPoint d r b s∧IsPrimitiveRoot (cycleMultiplier d r b s) l := by
  obtain ⟨b,hb,hμ⟩:=hr
  let s:=minimalPeriod (criticalIter d r) b
  have hs:ExactPeriodicPoint d r b s:=periodicPoint_minimalPeriod hb
  obtain ⟨k,hk⟩:s∣n:=(show IsPeriodicPt (criticalIter d r) n b from hb.2).minimalPeriod_dvd
  have hk0:0<k:=by
    by_contra! h
    have he:k=0:=by omega
    rw [hk,he,mul_zero] at hn
    omega
  have hPow:(cycleMultiplier d r b s)^k=1:=by rw [hk,cycleMultiplier_multiple hs.periodic] at hμ;exact hμ
  let μ:=cycleMultiplier d r b s
  let l:=orderOf μ
  have hl:0<l:=(isOfFinOrder_iff_pow_eq_one.2 ⟨k,hk0,hPow⟩).orderOf_pos
  have hPrim:IsPrimitiveRoot μ l:=IsPrimitiveRoot.orderOf μ
  obtain ⟨hPer,hDiv⟩:=parabolic_parameter_landed_phase_exact_period hd hl E hE hs hPrim hRay
  have hN:n=s*l:=le_antisymm (hMin _ (Nat.mul_pos hs.1 hl) hPer) (Nat.le_of_dvd hn (hDiv n hn hU))
  exact ⟨s,l,hs.1,hl,hN.symm,b,hs,hPrim⟩

/-- Every actual parabolic parameter of type (s,l) is on the
closure of a genuine exact-period s*l hyperbolic COMPONENT CENTER. -/
theorem actual_center_at_typed_ray_root {d s l:ℕ}(hd:2≤d)(hl:0<l)
    {r b:ℂ}(hb:ExactPeriodicPoint d r b s)(hPrim:IsPrimitiveRoot (cycleMultiplier d r b s) l):
    ∃ a:ℂ,IsCenter d a (s*l)∧r∈closure (connectedComponentIn (hyperbolicLocus d) a):=by
  have hExist:∃ c∈attractingPeriodLocus d (s*l),r∈closure (connectedComponentIn (hyperbolicLocus d) c):=by
    by_cases h:l=1
    · have he:‖cycleMultiplier d r b s‖=1:=
        Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one hl.ne'
      simpa [h] using nonrepelling_exact_in_same_period_component_closure hd hb he.le
    · exact actual_satellite_component_exists hd (by omega) hb hPrim
  obtain ⟨c,hc,hr⟩:=hExist
  obtain ⟨A⟩:=hyperbolicComponent_biholomorphic_multiplier_chart hd hc
  exact ⟨A.center,A.center_exact,by rwa [←connectedComponentIn_eq A.center_mem]⟩

/-- Every non-main center has a genuine n-fixed repelling
critical-value boundary mark with two actual landed n-periodic
rays. Both contact and primitive center cases are physical. -/
theorem actual_center_multiray_mark {d n:ℕ}(hd:2≤d){a:ℂ}
    (ha:IsCenter d a n)(hn:2≤n):
    ∃ y∈frontier (fatouComponent d a a),
      orbitPoint d a y n=y∧1<‖cycleMultiplier d a y n‖∧
      ∃ A B:ℝ,A∈landingAngles d hd a y∧B∈landingAngles d hd a y∧phaseAngle A≠phaseAngle B∧
        (phaseAngle A)^(d^n)=phaseAngle A := by
  rcases center_phase_dichotomy hd ha with hDisj|hContact
  · obtain ⟨M⟩:=actual_marked_coordinates hd ha
    obtain ⟨y,hy,hyP,hyRep,A,B,_,_,hA,hB,hne,hAP,_⟩:=
      actual_primitive_ray_divider hd ha M (by simpa [phaseFatou,U,Z,orbitPoint] using hDisj) hn
    have hyFr:y∈frontier (fatouComponent d a a):=by
      change y∈frontier (fatouComponent d a (orbitPoint d a 0 1)) at hy
      simpa [orbitPoint,criticalIter,zero_pow (show d≠0 by omega)] using hy
    exact ⟨y,hyFr,hyP.periodic.2,hyRep,A,B,hA,hB,hne,hAP⟩
  · obtain ⟨y,hy⟩:=hContact
    let z:=criticalIter d a y
    have hz:z∈phaseContacts d a n 1:=(phase_contacts_step_bijective hd ha 0).mapsTo hy
    obtain ⟨hzFr,hzFix,hzRep,A,B,_,_,hA,hB,hne,hAP,_⟩:=actual_shared_center_boundary_rays hd ha hn hz
    exact ⟨z,hzFr,hzFix,hzRep,A,B,hA,hB,hne,hAP⟩

/-- Complete data of a true center's own shortest characteristic
wake, including its independently constructed radial boundary
mark with neutral limiting return norm. -/
structure CenterWakeData {d:ℕ}(hd:2≤d)(E:ExteriorData d)(a:ℂ)(n:ℕ) where
  r:ℂ
  A:ℝ
  B:ℝ
  y:ℂ
  g:ℕ
  C:ℝ→ℂ
  Z:ℝ→ℂ
  hr:r∈closure (connectedComponentIn (hyperbolicLocus d) a)
  hPar:r∈parabolicReturnParameters d n
  hAB:A<B
  hB1:B<A+1
  hShort:B-A<1/2
  hLA:PeriodicLanded E r (phaseAngle A)
  hLB:PeriodicLanded E r (phaseAngle B)
  hSide:a∈connectedComponentIn
    (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
    (parameterStrip E (1,(A+B)/2))
  hy:ExactPeriodicPoint d a y g
  hA:A∈landingAngles d hd a y
  hB:B∈landingAngles d hd a y
  hC0:C 0=a
  hZ0:ExactPeriodicPoint d (C 0) (Z 0) g
  hC:ContinuousOn C (Ico 0 1)
  hZ:ContinuousOn Z (Ico 0 1)
  hHyp:∀t∈Ico (0:ℝ) 1,HasAttractingCycle d (C t)
  hFix:∀t∈Ico (0:ℝ) 1,orbitPoint d (C t) (Z t) n=Z t
  hEnd:Tendsto C (𝓝[<] (1:ℝ)) (𝓝 r)
  hNorm:Tendsto (fun t=>‖cycleMultiplier d (C t) (Z t) n‖) (𝓝[<] (1:ℝ)) (𝓝 1)

theorem actual_center_short_wake_data {d n:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){a:ℂ}(ha:IsCenter d a n)(hn:2≤n):
    Nonempty (CenterWakeData hd E a n):=by
  obtain ⟨w,hwF,hwP,hwRep,A,B,hA,hB,hne,hAP⟩:=actual_center_multiray_mark hd ha hn
  obtain ⟨r,hr,hrP,C,Z,hC0,hZ0,hC,hZ,hHyp,hFix,hEnd,hNe,hNorm⟩:=
    actual_center_boundary_mark_radial_path hd ha hn hwF hwP hwRep
  have hRep:1<‖cycleMultiplier d (C 0) (Z 0) n‖:=by rw [hC0,hZ0];exact hwRep
  have hAL:A∈landingAngles d hd (C 0) (Z 0):=by rw [hC0,hZ0];exact hA
  have hBL:B∈landingAngles d hd (C 0) (Z 0):=by rw [hC0,hZ0];exact hB
  obtain ⟨hPar,m,hm,hmd,P,Q,hPQ,hQ1,hPne,hPP,hQP,_,hPL,hQL,hInside,y,hy,hP,hQ,hMin,_,_,_⟩:=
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
    hC0,hg0,hC,hZ,hHyp,hFix,hEnd,hNorm⟩⟩

end GeneralMultibrot.ActualCharacteristicCenterRealization
