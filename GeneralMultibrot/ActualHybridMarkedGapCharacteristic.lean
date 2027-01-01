/-
Given the actually transported selected model sector and its true
adjacency, verify its genuine characteristic nature without importing
a model repelling/period/portrait assumption. Both exact model phase
period and repelling multiplier are derived through the genuine hybrid
conjugacy before invoking fixed characteristic uniqueness.
-/
module
public import GeneralMultibrot.ActualHybridRepellingTransfer
public import GeneralMultibrot.ActualHybridExactModelPhasePeriod
public import GeneralMultibrot.ActualFixedCharacteristicUniqueness

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualHybridRepellingTransfer GeneralMultibrot.ActualHybridExactModelPhasePeriod
open GeneralMultibrot.ActualFixedCharacteristicUniqueness GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPeriodicParameterLanding
noncomputable section
namespace GeneralMultibrot.ActualHybridMarkedGapCharacteristic
set_option maxHeartbeats 1500000

/-- A selected actual model gap, whose true critical value lies in that
physical sector and whose endpoints are consecutive actual intrinsic
phases, is genuinely characteristic. Model fixed point repelling and
exact relative ray period q are conclusions from the source data. -/
theorem actual_selected_hybrid_gap_is_characteristic {d n q:ℕ} (hd:2≤d) (hn:0<n) (hq:0<q)
    {c a b u:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    (hFix:orbitPoint d c b n=b) (hRep:1<‖cycleMultiplier d c b n‖)
    {J:ℂ→ℂ} {V V0:Set ℂ} (hVo:IsOpen V) (hV0o:IsOpen V0) (hb:b∈V0) (hV0V:V0⊆V)
    (hJc:ContinuousOn J V) (hOpen:∀W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    {H:ℂ→ℂ} (hI:InjOn H (actualLandedPhases d hd c b))
    (hEq:∀v∈actualLandedPhases d hd c b,H (v^(d^n))=(H v)^d)
    (hu:u∈actualLandedPhases d hd c b) (hUper:u^(d^(n*q))=u)
    (hUmin:∀k:ℕ,0<k→u^(d^k)=u→n*q≤k)
    {P Q:ℝ} (hPQ:NextGap (landingAngles d hd a (J b)) P Q) (hQ1:Q<P+1)
    (hP:phaseAngle P=H u) (haGap:a∈gapSector hd a (J b) P Q) :
    1<‖cycleMultiplier d a (J b) 1‖ ∧ (phaseAngle P)^(d^q)=phaseAngle P ∧
    (∀k:ℕ,0<k→(phaseAngle P)^(d^k)=phaseAngle P→q≤k) ∧
    ∀s t:ℝ,s∈landingAngles d hd a (J b)→t∈landingAngles d hd a (J b)→s<t→t<s+1→Q-P≤t-s := by
  have hModelFix:criticalIter d a (J b)=J b := by
    rw [←hConj b hb]
    change J (orbitPoint d c b n)=J b
    rw [hFix]
  have hModelNonzero:J b≠0 := by
    intro he
    have hfix' : PeriodicPointOfPeriod d a (J b) 1 := ⟨one_pos,hModelFix⟩
    have hμ : ‖cycleMultiplier d a (J b) 1‖<1 := by
      rw [cycleMultiplier_one,he,zero_pow (by omega),mul_zero,norm_zero];norm_num
    have hInt:=attracting_point_interior_filled hd hfix' hμ
    have hJ:=landing_mem_boundary hd (globalChart d hd) ha (norm_phaseAngle P) hPQ.1
    exact hJ.2 hInt
  have hModelMu:cycleMultiplier d a (J b) 1≠0 := by
    rw [cycleMultiplier_one]
    exact mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hModelNonzero)
  have hRepModel:=actual_repelling_transfers_open_conjugacy hFix hRep hVo hV0o hb hV0V hJc hOpen hConj hModelMu
  have hPer:=exact_model_phase_period_of_injective hd hn hc hFix hu hUper hUmin hI hEq
  rw [←hP] at hPer
  exact ⟨hRepModel,hPer.1,hPer.2,
    actual_fixed_adjacent_critical_sector_is_characteristic hd hq ha hModelFix hRepModel hPQ hQ1 hPer.1 hPer.2 haGap⟩

end GeneralMultibrot.ActualHybridMarkedGapCharacteristic
