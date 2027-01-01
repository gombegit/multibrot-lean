/-
Private general-degree Multibrot. At the second parameter, the very
same physical marked ray pair and the two transferred actual old
critical-orbit side witnesses force a genuine intrinsic dividing
portrait in the ALREADY chosen old chart. Its relative period q and
the true selected intrinsic characteristic gap are then forced. No
new arbitrary chart, tuning label, or model angle equality assumed.
-/
module
public import GeneralMultibrot.ActualIntrinsicDividerCharacteristic
public import GeneralMultibrot.ActualHybridIntrinsicDivider
public import GeneralMultibrot.ActualHybridAccessSeparation
public import GeneralMultibrot.ActualPeriodicParameterLanding

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualHybridIntrinsicDivider GeneralMultibrot.ActualIntrinsicDividerCharacteristic
open GeneralMultibrot.ActualHybridPhaseEquivariance GeneralMultibrot.ActualHybridPhaseOnto
open GeneralMultibrot.ActualHybridAccessSeparation
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualSatelliteAllPhaseCard
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualPeriodicParameterLanding
noncomputable section
namespace GeneralMultibrot.ActualSuppliedChartCommonCharacteristic
set_option maxHeartbeats 2200000

/-- Same actual chart, same already-transferred true physical pair,
and specified two old-return critical orbit witnesses suffice for the
complete intrinsic characteristic selection. Exact q is inherited
from the true source portrait, not from a model-period assumption. -/
theorem actual_supplied_chart_common_characteristic {d n q:ℕ}
    (hd:2≤d) (hn:0<n) (hq:2≤q)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d) (L:LittleReturn d c n)
    (h0:(0:ℂ)∈littleFill L) (hb:b∈littleFill L)
    (hPer:ExactPeriodicPoint d c b n) (hRep:1<‖cycleMultiplier d c b n‖)
    {J:ℂ→ℂ} (hJ0:J 0=0) (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    {V0:Set ℂ} (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    {A B:ℝ} (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^(n*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n*q≤k)
    (hCrit:(criticalIter d c)^[n] 0∈gapSector hd c b A B)
    (hOpp:((criticalIter d c)^[n])^[q] 0∈gapSector hd c b B (A+1))
    (hAway:∀j:ℕ,((criticalIter d c)^[n])^[j] 0≠b) :
    ∃ H:ℂ→ℂ,∃ P Q:ℝ,
      BijOn H (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)) ∧
      Nat.card (actualLandedPhases d hd a (J b))=q ∧
      (∀u∈actualLandedPhases d hd c b,
        H (u^(d^n))=(H u)^d ∧
        Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 (H u))) ∧
      NextGap (landingAngles d hd a (J b)) P Q ∧ Q<P+1 ∧
      ((H (phaseAngle A)=phaseAngle P ∧ H (phaseAngle B)=phaseAngle Q)∨
       (H (phaseAngle A)=phaseAngle Q ∧ H (phaseAngle B)=phaseAngle P)) ∧
      J '' (littleFill L∩gapSector hd c b A B)=filledJuliaSet d a∩gapSector hd a (J b) P Q ∧
      a∈gapSector hd a (J b) P Q ∧ 1<‖cycleMultiplier d a (J b) 1‖ ∧
      (phaseAngle P)^(d^q)=phaseAngle P ∧ (∀k:ℕ,0<k→(phaseAngle P)^(d^k)=phaseAngle P→q≤k) ∧
      (∀j:ℕ,((criticalIter d c)^[n])^[j+1] 0∈gapSector hd c b A B ↔
        (criticalIter d a)^[j] a∈gapSector hd a (J b) P Q) ∧
      ((criticalIter d c)^[n])^[q] 0∈gapSector hd c b B (A+1) := by
  let K:=littleFill L
  let F:=(criticalIter d c)^[n]
  have hFix:F b=b:=hPer.periodic.2
  have hμ:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hq0:0<q:=by omega
  have hnq:0<n*q:=Nat.mul_pos hn hq0
  have hUV:L.U⊆L.V:=subset_closure.trans L.closureIn
  have hKVL:K⊆L.V:=(littleFill_subset_U L).trans hUV
  have hKG:K⊆filledJuliaSet d c:=by
    intro z hz
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  have hFInv:MapsTo F K K:=fun _ hz=>littleFill_return_invariant L hz
  have hFk:∀j:ℕ,F^[j] 0∈K:=fun j=>(hFInv.iterate j) h0
  have hSides:
      let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
      (K∩connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))).Nonempty∧
      (K∩connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))).Nonempty:=by
    dsimp only
    refine ⟨⟨F 0,hFInv h0,hCrit⟩,⟨F^[q] 0,hFk q,?_⟩⟩
    exact (opposite_sector_eq hd c b A B) ▸ hOpp
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  have hA0:phaseAngle A∈markedPhases d n q hd c b:=⟨norm_phaseAngle A,hAP,hG.1⟩
  have hBP:=(actual_orbit_angle_exact_period hd hc hPer hμ hnq hG.1 hAP hAM 0 hG.2.1).1
  have hB0:phaseAngle B∈markedPhases d n q hd c b:=⟨norm_phaseAngle B,hBP,hG.2.1⟩
  obtain ⟨H0,hH0,hOnto⟩:=actual_marked_phase_onto hd hn hq0 hc ha L hJc hJi hVo hKV hVU hConj hImg hb hFix hA0
  have hAprops:=hH0 _ hA0
  have hBprops:=hH0 _ hB0
  have hALim:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 (H0 (phaseAngle A))):=by
    simp only [physicalStrip_eq_angle_ray];exact hAprops.2.2.1
  have hBLim:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (H0 (phaseAngle B))):=by
    simp only [physicalStrip_eq_angle_ray];exact hBprops.2.2.1
  have hNe:H0 (phaseAngle A)≠H0 (phaseAngle B):=
    transferred_phases_distinct_of_two_sides hd hc ha hG.2.2.1 hB1 hAL hBL
      (littleFill_isCompact L) hb hKG L.Vopen hKVL hJc hJi hOpen hImg
      hAprops.1 hBprops.1 hAprops.2.2.2.1 hALim hBLim hSides
  have hDiv:∃v∈actualLandedPhases d hd a (J b),∃w∈actualLandedPhases d hd a (J b),v≠w:=
    ⟨H0 (phaseAngle A),⟨hAprops.1,hAprops.2.2.2.1⟩,
     H0 (phaseAngle B),⟨hBprops.1,hBprops.2.2.2.1⟩,hNe⟩
  have hModFix:criticalIter d a (J b)=J b:=by
    rw [←hConj b (hKV hb),show (criticalIter d c)^[n] b=b from hFix]
  have hJb:J b≠0:=by
    intro he
    have hp:PeriodicPointOfPeriod d a (J b) 1:=⟨one_pos,hModFix⟩
    have hAt:‖cycleMultiplier d a (J b) 1‖<1:=by
      rw [cycleMultiplier_one,he,zero_pow (by omega),mul_zero,norm_zero]
      norm_num
    have hInt:=attracting_point_interior_filled hd hp hAt
    have hL:=landing_mem_boundary hd (globalChart d hd) ha hAprops.1 hAprops.2.2.2.1
    exact hL.2 hInt
  obtain ⟨r,hr,H,hBij,hCard,hCardA,hExact⟩:=actual_hybrid_intrinsic_divider_phase_bijection hd hn hc ha L
    hJc hJi hOpen hVo hKV hVU hConj hImg hb hPer hRep hJb hDiv
  have hCard0:Nat.card (actualLandedPhases d hd c b)=q:=
    actual_satellite_orbit_phase_count hd hq hc hPer hRep hG.1 hG.2.1 (phaseAngle_ne_of_strict_turn hG.2.2.1 hB1) hAP hAM 0
  have hrq:r=q:=hCard.symm.trans hCard0
  rw [hrq] at hCardA
  have hPhase:∀u∈actualLandedPhases d hd c b,
      H (u^(d^n))=(H u)^d∧Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 (H u)):=
    fun u hu=>⟨(hExact u hu).1,(hExact u hu).2.2⟩
  obtain ⟨P,Q,hPQ,hQ1,hEnds,hSel,haS,hRep',hPp,hPm,hRec,hOpp'⟩:=
    actual_chart_characteristic_with_critical_orbit hd hn hq hc ha L h0 hb hPer hRep hJ0 hJc hJi hOpen
      hImg hVo hKV hVU hConj hBij hPhase hG hB1 hAP hAM hCrit hAway
  exact ⟨H,P,Q,hBij,hCardA,hPhase,hPQ,hQ1,hEnds,hSel,haS,hRep',hPp,hPm,hRec,hOpp'⟩

end GeneralMultibrot.ActualSuppliedChartCommonCharacteristic
