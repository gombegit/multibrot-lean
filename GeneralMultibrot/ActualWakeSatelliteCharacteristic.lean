/-
Actual characteristic satellite wake: its complete dynamical ray
orbit (not merely the two chosen endpoints) is identical throughout
the nonparabolic part of the connected wake. The exact smaller
physical point period persists, and the all-angle count q forces
the entire angular orbit. Thus the original characteristic mark
and critical-value side are genuine at every tested such parameter.
-/
module
public import GeneralMultibrot.ActualNarrowCopyLocus
public import GeneralMultibrot.ActualPhaseAInnerRotation
public import GeneralMultibrot.ActualSatelliteAllPhaseCard

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualSatelliteAllPhaseCard
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualPhaseAInnerRotation GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualSatellitePortraitWakeRoot GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualCFreeGapPullback
namespace GeneralMultibrot.ActualWakeSatelliteCharacteristic
set_option maxHeartbeats 2200000

theorem actual_satellite_full_orbit_angles_eq {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {a b x y:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (hRep:1<‖cycleMultiplier d a x p‖)(hRep':1<‖cycleMultiplier d b y p‖)
    {A B:ℝ}(hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hA':A∈landingAngles d hd b y)(hB':B∈landingAngles d hd b y)
    (hne:phaseAngle A≠phaseAngle B)(hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k):
    ∀j:ℕ,landingAngles d hd a (orbitPoint d a x j)=landingAngles d hd b (orbitPoint d b y j):=by
  have hn:0<p*q:=Nat.mul_pos hx.1 (by omega)
  have hMu:cycleMultiplier d a x p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hMu':cycleMultiplier d b y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep').ne')
  have hCard:=actual_satellite_orbit_phase_count hd hq ha hx hRep hA hB hne hAP hAM
  have hCard':=actual_satellite_orbit_phase_count hd hq hb hy hRep' hA' hB' hne hAP hAM
  intro j
  let s:ℝ:=(d:ℝ)^j*A
  have hs:s∈landingAngles d hd a (orbitPoint d a x j):=phase_lands_iterate hd ha hA j
  have hs':s∈landingAngles d hd b (orbitPoint d b y j):=phase_lands_iterate hd hb hA' j
  have hS:=actual_orbit_angle_exact_period hd ha hx hMu hn hA hAP hAM j hs
  have hS':=actual_orbit_angle_exact_period hd hb hy hMu' hn hA' hAP hAM j hs'
  have hPeriod:=exact_periodic_shift hx j
  have hPeriod':=exact_periodic_shift hy j
  have hTransfer (c:ℂ)(hc:c∈multibrotSet d)(z:ℂ)(hP:ExactPeriodicPoint d c z p)
      (k:ℕ)(t:ℝ)(ht:s∈landingAngles d hd c z)
      (hPhase:phaseAngle s^(d^(p*k))=phaseAngle t):
      t∈landingAngles d hd c z:=by
    have h:=phase_lands_iterate hd hc ht (p*k)
    rw [show orbitPoint d c z (p*k)=z from
      (show IsPeriodicPt (criticalIter d c) p z from hP.periodic.2).mul_const k] at h
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle ((d:ℝ)^(p*k)*s))) _ _ at h
    rw [show (d:ℝ)^(p*k)=((d^(p*k):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,hPhase] at h
    exact h
  apply subset_antisymm
  · intro t ht
    obtain ⟨k,_,hk⟩:=actual_phase_orbit_reaches hd (by omega:0<q) ha hPeriod.periodic hs ht hS.1 hS.2 (hCard j)
    exact hTransfer b hb (orbitPoint d b y j) hPeriod' k t hs' hk
  · intro t ht
    obtain ⟨k,_,hk⟩:=actual_phase_orbit_reaches hd (by omega:0<q) hb hPeriod'.periodic hs' ht hS'.1 hS'.2 (hCard' j)
    exact hTransfer a ha (orbitPoint d a x j) hPeriod k t hs hk

theorem actual_wake_satellite_characteristic_off_parabolic {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1<‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α<β→β<α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
      (parameterStrip E (1,(A+B)/2))\parabolicReturnParameters d (p*q))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d (p*q)⊆repellingColandingLocus d hd (p*q) (phaseAngle A) (phaseAngle B))
    {c:ℂ}(hc:c∈multibrotSet d)
    (hcW:c∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
      (parameterStrip E (1,(A+B)/2))\parabolicReturnParameters d (p*q)):
    ∃y:ℂ,ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
      A∈landingAngles d hd c y∧B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a x j)=landingAngles d hd c (orbitPoint d c y j))∧
      c∈gapSector hd c y A B∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),α∉Ioo A B)∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),
        Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) (gapSector hd c y A B)):=by
  have hn:0<p*q:=Nat.mul_pos hx.1 (by omega)
  obtain ⟨_,_,y,hyN,hRepN,hyA,hyB⟩:=hW hcW
  rw [show actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) c (phaseAngle A) (p*q)=
      rayPt (fun v=>globalChi d hd v.1 v.2) c (phaseAngle A) from by funext t;rw [actualPeriodicRay,dite_eq_left hc]] at hyA
  rw [show actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) c (phaseAngle B) (p*q)=
      rayPt (fun v=>globalChi d hd v.1 v.2) c (phaseAngle B) from by funext t;rw [actualPeriodicRay,dite_eq_left hc]] at hyB
  let l:=minimalPeriod (criticalIter d c) y
  have hyE:ExactPeriodicPoint d c y l:=periodicPoint_minimalPeriod hyN
  have hEq:p=l:=actual_wake_landing_exact_period_same hd hn E hE hAP hrA.2.2 hrB.2.2 hW ha hc haW hcW hx hyE hA hyA
  have hy:ExactPeriodicPoint d c y p:=hEq.symm ▸ hyE
  have hμ:1<‖cycleMultiplier d c y p‖:=by
    rw [cycleMultiplier_multiple hy.periodic,norm_pow] at hRepN
    by_contra! h
    exact (not_le_of_gt hRepN) (pow_le_one₀ (norm_nonneg _) h)
  have hEqAngles:=actual_satellite_full_orbit_angles_eq hd hq ha hc hx hy hRep hμ hA hB hyA hyB
    (phaseAngle_ne_of_strict_turn hAB hB1) hAP hAM
  have hCMin(j:ℕ)(α β:ℝ)(hα:α∈landingAngles d hd c (orbitPoint d c y j))
      (hβ:β∈landingAngles d hd c (orbitPoint d c y j))(hαβ:α<β)(hβ1:β<α+1):B-A≤β-α:=
    hMin j α β ((hEqAngles j).symm ▸ hα) ((hEqAngles j).symm ▸ hβ) hαβ hβ1
  have hCEx(j:ℕ)(α:ℝ)(hα:α∈landingAngles d hd c (orbitPoint d c y j)):α∉Ioo A B:=
    hEx j α ((hEqAngles j).symm ▸ hα)
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hyA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hyB
  have hApproach:=actual_sector_isPreconnectedApproachAt hd hc hAB hB1 hAL hBL
  have hmu0:cycleMultiplier d c y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hμ).ne')
  have hC:=shortest_gap_critical_value_and_exclusion hd hc hy hmu0 (i:=0) hy.1 hAB hB1
    (by rw [orbitPoint_zero];exact hyA) (by rw [orbitPoint_zero];exact hyB) hCMin hCEx (by simpa only [orbitPoint_zero] using hApproach)
  exact ⟨y,hy,hμ,hyA,hyB,hEqAngles,by simpa only [gapSector,orbitPoint_zero] using hC.1,hCEx,by simpa only [gapSector,orbitPoint_zero] using hC.2⟩

end GeneralMultibrot.ActualWakeSatelliteCharacteristic
