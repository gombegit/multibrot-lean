/-
A genuine satellite component center occupies its actual narrow
survivor copy, not just the broad characteristic wake. The closed,
selected physical return component is identified by regularity of the
center's true contact and the actual critical-value Fatou basin.
-/
module
public import GeneralMultibrot.ActualNarrowCopyLocus
public import GeneralMultibrot.ActualSatelliteCopyStage
public import GeneralMultibrot.ActualShortWakeCenterMatching
public import GeneralMultibrot.UnboundedSatelliteCapIncidence
public import GeneralMultibrot.UnboundedActualSatelliteMinWakeFull
public import GeneralMultibrot.ActualWakeNarrowCopyReturn

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedSatelliteCapIncidence
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification
open GeneralMultibrot.ActualHybridRegularLift GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualNarrowSampleComponent
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualShortWakeCenterMatching
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.UnboundedActualSatelliteMinWakeFull
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnramifiedRaySwitch
namespace GeneralMultibrot.ActualSatelliteCenterNarrowMembership
set_option maxHeartbeats 1800000

theorem actual_center_marked_basin_narrow_mem {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)(hn:2≤n)
    (G:MarkedPhaseFamily d n c){y:ℂ}(hy:G.H 1 1=y)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hReg:y∉criticalValueSet d c n)
    (hBasin:G.H 1 '' ball 0 1⊆sectorBelow hd c A B 1 y):
    ∀k:ℕ,criticalOrbit d c (n*k+1)∈narrowPuzzle hd c n A B:=by
  let F:=(criticalIter d c)^[n]
  let D:=sectorBelow hd c A B 1 y
  let W:=connectedComponentIn (F⁻¹' D) c
  let P:=G.H 1 '' ball 0 1
  obtain ⟨C,hC⟩:=G.chart 1 (by omega)
  have hG0:G.H 1 0=c:=by
    rw [hC,C.base]
    change criticalIter d c 0=c
    exact criticalIter_zero (by omega) c
  have hcP:c∈P:=⟨0,mem_ball_self one_pos,hG0⟩
  have hPF:MapsTo F P P:=by
    rintro _ ⟨w,hw,rfl⟩
    have hPow:=actual_phase_power_return hd hc G (j:=1) (by omega) 1 (mem_ball_zero_iff.1 hw).le
    have he:F (G.H 1 w)=G.H 1 (w^d):=by simpa [F] using hPow
    rw [he]
    exact ⟨w^d,mem_ball_zero_iff.2 (by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw) (by omega)),rfl⟩
  have hcF:F c=c:=by
    have hPow:=actual_phase_power_return hd hc G (j:=1) (by omega) 1 (b:=0) (by simp)
    simpa [F,hG0,zero_pow (by omega:d≠0)] using hPow
  have hyF:F y=y:=by
    have hPow:=actual_phase_power_return hd hc G (j:=1) (by omega) 1 (b:=1) (by simp)
    simpa [F,hy] using hPow
  have hPC:IsPreconnected P:=(convex_ball (0:ℂ) 1).isPreconnected.image _
    ((hC.symm ▸ C.cont).mono ball_subset_closedBall)
  have hPW:P⊆W:=hPC.subset_connectedComponentIn hcP (fun z hz=>hBasin (hPF hz))
  have hyP:y∈closure P:=by
    have hP:P=fatouComponent d c ((criticalIter d c)^[1] 0):=by
      dsimp [P];rw [hC,C.bijInner.image_eq];simp only [iterate_one]
    rw [hP,←hy,hC]
    exact C.bijClosed.mapsTo (by simp)
  have hyW:y∈closure W:=closure_mono hPW hyP
  have hSample:narrowSample hd c n A B∈W:=
    (actual_narrow_sample_iff_mark_contact hd hc.mem_multibrotSet hAB hB1 one_pos hA hB hAP hyF hReg (a:=c)).2 hyW
  have hEq:narrowPuzzle hd c n A B=W:=by
    rw [actual_narrow_puzzle_eq_raw_component hd hc.mem_multibrotSet hAB hB1 hA hB hAP]
    exact (connectedComponentIn_eq hSample).symm
  intro k
  have hRet:criticalOrbit d c (n*k+1)=c:=by
    change (criticalIter d c)^[n*k+1] 0=c
    rw [iterate_succ_apply,criticalIter_zero (by omega),iterate_mul]
    exact (show IsFixedPt F c from hcF).iterate k
  rw [hRet,hEq]
  exact hPW hcP

theorem actual_satellite_center_in_own_narrow_copy {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c r b:ℂ}(hc:IsCenter d c (p*q))
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d r b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) q):
    ∃ A B:ℝ,A<B∧B-A<1/2∧
      (phaseAngle A)^(d^(p*q))=phaseAngle A∧(phaseAngle B)^(d^(p*q))=phaseAngle B∧
      PeriodicLanded E r (phaseAngle A)∧PeriodicLanded E r (phaseAngle B)∧
      c∈actualNarrowCopy hd E (p*q) A B r∧
      ∃y:ℂ,y∈phaseContacts d c (p*q) 1∧A∈landingAngles d hd c y∧B∈landingAngles d hd c y:=by
  let n:=p*q
  have hn:2≤n:=by dsimp [n];nlinarith [hb.1]
  obtain ⟨A,B,hAB,hB1,hAP,hBP,hLA,hLB,hW,y,hy,hA,hB,hMin,hContact,hcU,hOut⟩:=
    actual_satellite_center_characteristic_full_wake hd hq E hE hc hr hb hPrim
  obtain ⟨v,hv,i,hyv⟩:=hContact
  have hCon:(phaseContacts d c n 0).Nonempty:=by
    obtain ⟨z,hz,hzv⟩:=(phase_contacts_step_bijective hd hc 0).surjOn hv
    exact ⟨z,hz⟩
  obtain ⟨q₀,g,hq₀,hgn,hgd,hRep,hQ,_⟩:=actual_center_contact_classification hd hc hCon
  have hqN:PeriodicPointOfPeriod d c q₀ n:=by
    obtain ⟨k,hk⟩:=hgd
    refine ⟨by omega,?_⟩
    change orbitPoint d c q₀ (p*q)=q₀
    rw [hk]
    exact (show IsPeriodicPt (criticalIter d c) g q₀ from hq₀.periodic.2).mul_const k
  have hv₀:v=orbitPoint d c q₀ 1:=by rwa [hQ 1,mem_singleton_iff] at hv
  let j:ℕ:=(1+i)%n
  have hj:j<n:=Nat.mod_lt _ (by omega)
  have hyj:y=orbitPoint d c q₀ j:=by rw [hyv,hv₀,←orbitPoint_add,orbitPoint_mod_period hqN,add_comm i 1]
  have hNo:∀θ∈Ioo A B,θ∉landingAngles d hd c y:=by
    intro θ hθ ht
    have h:=hMin 0 A θ (by simpa [orbitPoint] using hA) (by simpa [orbitPoint] using ht) hθ.1 (hθ.2.trans hB1)
    linarith [hθ.2]
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hOut':∀l,orbitPoint d c q₀ l∉gapSector hd c y A B:=by
    intro l
    let k:=n-j+l
    have he:orbitPoint d c y k=orbitPoint d c q₀ l:=by
      rw [hyj,←orbitPoint_add,show k+j=l+n by dsimp [k];omega,orbitPoint_add,hqN.2]
    rw [←he];exact hOut k
  have hyN:orbitPoint d c y n=y:=by rw [hyj,←orbitPoint_add,add_comm n j,orbitPoint_add,hqN.2]
  obtain ⟨G,hG,_,_,_,_,hBasin,_,_,_⟩:=actual_satellite_cap_data hd hc (by omega) hj hyj hQ
    hAB hB1 hAL hBL hNo hcU hOut' hyN
  have hμ:cycleMultiplier d c y n≠0:=by
    have hqM:cycleMultiplier d c q₀ n≠0:=by
      obtain ⟨k,hk⟩:=hgd
      change cycleMultiplier d c q₀ (p*q)≠0
      rw [hk,cycleMultiplier_multiple hq₀.periodic]
      exact pow_ne_zero _ (norm_pos_iff.1 (zero_lt_one.trans hRep))
    rw [hyj,cycleMultiplier_periodic_shift hqN]
    exact hqM
  have hyReg:y∉criticalValueSet d c n:=not_mem_criticalValueSet_iff.2
    (fun k _ _=> (center_critical_orbit_avoids_regular_periodic hd hc ⟨by omega,hyN⟩ hμ k).symm)
  have hyNe:y≠0:=fun h=>hμ (by rw [h];exact hc.multiplier_zero hd)
  have hShort:B-A<1/2:=(shortest_actual_gap_lt_inv_degree hd hc.mem_multibrotSet hyNe hAB hB1 hA hB
    (fun α β hα hβ hlt h1=>hMin 0 α β (by simpa [orbitPoint] using hα) (by simpa [orbitPoint] using hβ) hlt h1)).trans_le
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
  have hContactY:y∈phaseContacts d c n 1:=by
    have he: y=orbitPoint d c q₀ 1:=(actual_satellite_sector_incidence hd hc (by omega) hj hyj hQ
      hAB hB1 hAL hBL hNo hcU hOut').1
    rw [hQ 1,mem_singleton_iff];exact he
  have hMem:=actual_center_marked_basin_narrow_mem hd hc hn G hG hAB hB1 hA hB hAP hyReg hBasin
  exact ⟨A,B,hAB,hShort,hAP,hBP,⟨norm_phaseAngle A,⟨n,by omega,hAP⟩,hLA⟩,
    ⟨norm_phaseAngle B,⟨n,by omega,hBP⟩,hLB⟩,⟨hc.mem_multibrotSet,Or.inr ⟨hW,fun k=>subset_closure (hMem k)⟩⟩,y,hContactY,hA,hB⟩


theorem narrowPuzzle_int_shift {d n:ℕ}(hd:2≤d)(c:ℂ)(A B:ℝ)(k:ℤ):
    narrowPuzzle hd c n (A+k) (B+k)=narrowPuzzle hd c n A B:=by
  have hPhase:narrowPhases d n (A+k) (B+k)=narrowPhases d n A B:=by simp [narrowPhases,phaseAngle_add_int]
  have hSample:narrowSample hd c n (A+k) (B+k)=narrowSample hd c n A B:=by
    rw [show narrowSample hd c n (A+k) (B+k)=physicalStrip hd c (1/(2*(d:ℝ)^n),narrowAngle d n (A+k) (B+k)) from rfl,
      show narrowSample hd c n A B=physicalStrip hd c (1/(2*(d:ℝ)^n),narrowAngle d n A B) from rfl]
    rw [show narrowAngle d n (A+k) (B+k)=narrowAngle d n A B+k by
      unfold narrowAngle;ring,physical_turn]
  unfold narrowPuzzle
  rw [hPhase,hSample]

theorem actualNarrowCopy_int_shift {d n:ℕ}(hd:2≤d)(E:ExteriorData d)(A B:ℝ)(r:ℂ)(k:ℤ):
    actualNarrowCopy hd E n (A+k) (B+k) r=actualNarrowCopy hd E n A B r:=by
  have hWake:Wake E (A+k) (B+k) r (parameterStrip E (1,((A+k)+(B+k))/2))=
      Wake E A B r (parameterStrip E (1,(A+B)/2)):=by
    unfold Wake Cut
    rw [closedParameterRay_eq_phase hd E,closedParameterRay_eq_phase hd E,
      closedParameterRay_eq_phase hd E,closedParameterRay_eq_phase hd E,
      phaseAngle_add_int,phaseAngle_add_int,show ((A+(k:ℝ))+(B+(k:ℝ)))/2=(A+B)/2+k by ring,
      parameterStrip_turn]
  unfold actualNarrowCopy
  simp only [hWake,narrowPuzzle_int_shift]

theorem actual_stage_center_mark {d p q:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(S:Stage hd E a p q):S.center∈S.copy∧
      ∃y:ℂ,y∈phaseContacts d S.center (p*q) 1∧S.A∈landingAngles d hd S.center y∧S.B∈landingAngles d hd S.center y:=by
  obtain ⟨A,B,hAB,hShort,hAP,hBP,hLA,hLB,hMem,y,hy,hA,hB⟩:=
    actual_satellite_center_in_own_narrow_copy hd S.q_ge E hE S.centerExact S.rootInCenterClosure
      S.rootExact S.rootPrimitive
  have hPar:S.r∈parabolicReturnParameters d (p*q):=by
    refine ⟨S.rootPoint,⟨S.pos,(show IsPeriodicPt (criticalIter d S.r) p S.rootPoint from S.rootExact.periodic.2).mul_const q⟩,?_⟩
    rw [cycleMultiplier_multiple S.rootExact.periodic,S.rootPrimitive.pow_eq_one]
  obtain ⟨⟨k,hAk,hBk⟩,_⟩:=actual_equal_short_wake hd S.pos E hE hPar S.AB S.short hAB hShort
    S.leftRay S.rightRay hLA hLB
  rw [hAk,hBk,actualNarrowCopy_int_shift] at hMem
  have hAy:S.A∈landingAngles d hd S.center y:=by
    have he:phaseAngle A=phaseAngle S.A:=by rw [hAk,phaseAngle_add_int]
    change Tendsto (DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) S.center (phaseAngle S.A)) (𝓝[>] 0) (𝓝 y)
    rw [←he];exact hA
  have hBy:S.B∈landingAngles d hd S.center y:=by
    have he:phaseAngle B=phaseAngle S.B:=by rw [hBk,phaseAngle_add_int]
    change Tendsto (DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) S.center (phaseAngle S.B)) (𝓝[>] 0) (𝓝 y)
    rw [←he];exact hB
  exact ⟨hMem,y,hy,hAy,hBy⟩

theorem actual_stage_center_mem_copy {d p q:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(S:Stage hd E a p q):S.center∈S.copy:=
  (actual_stage_center_mark hd E hE S).1

end GeneralMultibrot.ActualSatelliteCenterNarrowMembership
