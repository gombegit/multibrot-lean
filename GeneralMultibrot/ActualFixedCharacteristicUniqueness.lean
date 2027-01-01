/-
At a genuine repelling fixed point, a consecutive landed ray sector
containing the true critical value is the actual shortest
characteristic gap. This uses previously proved actual characteristic
existence and actual angular nesting, not a symbolic marking.
-/
module
public import GeneralMultibrot.ActualCriticalGapAncestor
public import GeneralMultibrot.ActualCharacteristicSector

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualCriticalGapAncestor GeneralMultibrot.ActualCharacteristicSector
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCharacteristicGapWidth
noncomputable section
namespace GeneralMultibrot.ActualFixedCharacteristicUniqueness
set_option maxHeartbeats 1000000

/-- Genuine characteristic shortest-gap identification on the actual
model polynomial. Sector membership of c distinguishes the correct
adjacent interval, including the two-ray case. -/
theorem actual_fixed_adjacent_critical_sector_is_characteristic {d q:ℕ} (hd:2≤d) (hq:0<q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hFix:criticalIter d c b=b)
    (hRep:1<‖cycleMultiplier d c b 1‖) {A B:ℝ}
    (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀k:ℕ,0<k → (phaseAngle A)^(d^k)=phaseAngle A → q≤k)
    (hcU:c∈gapSector hd c b A B) :
    ∀s t:ℝ,s∈landingAngles d hd c b→t∈landingAngles d hd c b→s<t→t<s+1→B-A≤t-s := by
  have hp1:IsPeriodicPt (criticalIter d c) 1 b := hFix
  have hp:ExactPeriodicPoint d c b 1 :=
    ⟨one_pos,le_antisymm (hp1.minimalPeriod_le one_pos) (hp1.minimalPeriod_pos one_pos)⟩
  have hAB:=hG.2.2.1
  obtain ⟨i,hi,C,D,_,_,hCD,hD1,hC,hD,_,_,_,_,_,hcV,hMin,hEx,_⟩ :=
    actual_repelling_characteristic_sector hd hc hp hRep hq hG.1 hG.2.1
      (phaseAngle_ne_of_strict_turn hAB hB1) hAP hAM
  have hi0:i=0 := by omega
  subst i
  change c∈gapSector hd c b C D at hcV
  have hC':C∈landingAngles d hd c b := hC
  have hD':D∈landingAngles d hd c b := hD
  have hAV (s:ℝ) (hs:s∈landingAngles d hd c b):
      Disjoint (GeneralMultibrot.ActualDynamicalSectorSeparation.actualClosedRay hd c s b) (gapSector hd c b C D) := (hEx 0 s hs).2
  have hEX (s:ℝ) (hs:s∈landingAngles d hd c b):s∉Ioo C D := (hEx 0 s hs).1
  obtain ⟨k,hkA,hkB⟩:=actual_critical_gap_angle_contains hd hc hCD hD1 hAB hB1 hC' hD' hG.1 hG.2.1 hcV hcU
    (hAV A hG.1) (hAV B hG.2.1) (fun l=>hEX _ (landingAngles_add_int hG.1 l)) (fun l=>hEX _ (landingAngles_add_int hG.2.1 l))
  have hG':NextGap (landingAngles d hd c b) (A+k) (B+k) := nextGap_shift (fun _ ht l=>landingAngles_add_int ht l) hG k
  have hCA:A+(k:ℝ)=C := by
    apply le_antisymm hkA
    by_contra! he
    exact hG'.2.2.2.2 C hC' ⟨he,hCD.trans_le hkB⟩
  have hDB:B+(k:ℝ)=D := by
    apply le_antisymm ?_ hkB
    by_contra! he
    exact hG'.2.2.2.2 D hD' ⟨hkA.trans_lt hCD,he⟩
  intro s t hs ht hst ht1
  have hh:=hMin 0 s t hs ht hst ht1
  linarith

end GeneralMultibrot.ActualFixedCharacteristicUniqueness
