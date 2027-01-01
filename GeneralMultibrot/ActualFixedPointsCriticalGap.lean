/-
Every other actual fixed point lies in the genuine critical gap of a
dividing repelling fixed point's satellite portrait (and outside the
characteristic critical-value sector). This is the exact old-beta
placement for the finite attachment count.
-/
module
public import GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
public import GeneralMultibrot.ActualConnectedPieceGap
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualFixedCriticalSector GeneralMultibrot.ActualFixedNoncriticalGaps
open GeneralMultibrot.ActualFixedCharacteristicSectorDiagram GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.ActualConnectedPieceGap GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualCharacteristicGapWidth
noncomputable section
namespace GeneralMultibrot.ActualFixedPointsCriticalGap
set_option maxHeartbeats 1400000

theorem actual_other_fixed_point_in_critical_gap {d q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b w:ℂ} (hc:c∈multibrotSet d) (hFix:criticalIter d c b=b)
    (hRep:1<‖cycleMultiplier d c b 1‖)
    (hWFix:criticalIter d c w=w) (hwb:w≠b)
    {A B C D:ℝ} (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hcS:c∈gapSector hd c b A B)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    (hCrit:NextGap (landingAngles d hd c b) C D) (hD1:D<C+1)
    (hBig:1/(d:ℝ)<D-C) (hCimg:(phaseAngle C)^d=phaseAngle A) :
    w∈gapSector hd c b C D ∧ w∉gapSector hd c b A B := by
  have hp1:IsPeriodicPt (criticalIter d c) 1 b := hFix
  have hp:ExactPeriodicPoint d c b 1 :=
    ⟨one_pos,le_antisymm (hp1.minimalPeriod_le one_pos) (hp1.minimalPeriod_pos one_pos)⟩
  have hWAll:∀k:ℕ,(criticalIter d c)^[k] w=w := by
    intro k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [Function.iterate_succ_apply',ih,hWFix]
  have hwK:w∈filledJuliaSet d c := by
    change Bornology.IsBounded (range fun k:ℕ=>(criticalIter d c)^[k] w)
    refine isBounded_iff_forall_norm_le.2 ⟨‖w‖,?_⟩
    rintro _ ⟨k,rfl⟩
    change ‖(criticalIter d c)^[k] w‖≤‖w‖
    rw [hWAll k]
  have hwSub:({w}:Set ℂ)⊆filledJuliaSet d c := by intro z hz;rw [mem_singleton_iff.1 hz];exact hwK
  have hbW:b∉({w}:Set ℂ) := fun he=>hwb (mem_singleton_iff.1 he).symm
  obtain ⟨x,y,hXY,hy1,hContain⟩ :=
    actual_connected_piece_inside_adjacent_gap hd (by omega:0<q) hc hp hRep hG.1 hG.2.1
      (phaseAngle_ne_of_strict_turn hG.2.2.1 hB1) hAP isPreconnected_singleton (singleton_nonempty w) hwSub hbW
  have hwXY:w∈gapSector hd c b x y := hContain (mem_singleton w)
  have hμ:cycleMultiplier d c b 1≠0 := norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hNotFixed(s:ℝ) (hs:s∈landingAngles d hd c b) : (phaseAngle s)^d≠phaseAngle s := by
    intro he
    have hPeriod:=actual_orbit_angle_exact_period hd hc hp hμ (by omega:0<q) hG.1 hAP hAM 0 hs
    have hq1:q≤1 := hPeriod.2 1 one_pos (by simpa only [pow_one] using he)
    omega
  have hwC:w∈gapSector hd c b C D := by
    by_cases he:phaseAngle x=phaseAngle C
    · obtain ⟨j,hj⟩:=phaseAngle_eq_iff.mp he
      have hGap:=nextGap_shift (fun s hs k=>landingAngles_add_int hs k) hCrit j
      rw [←hj] at hGap
      have hy:y=D+(j:ℝ) := by
        rcases lt_trichotomy y (D+(j:ℝ)) with hl|he|hr
        · exact (hGap.2.2.2.2 _ hXY.2.1 ⟨hXY.2.2.1,hl⟩).elim
        · exact he
        · exact (hXY.2.2.2.2 _ hGap.2.1 ⟨hGap.2.2.1,hr⟩).elim
      rwa [hj,hy,gapSector_int_shift] at hwXY
    · obtain ⟨_,X,Y,hTarget,hY1,hLen,hPX,hPY,hcOther,hBij⟩:=
        actual_noncritical_consecutive_gap_map hd hc hFix hRep hG hB1 hcS hCrit hBig hCimg hXY hy1 he
      have hMove:phaseAngle x≠phaseAngle X := fun hh=>hNotFixed x hXY.1 (hPX.trans hh.symm)
      have hwT:=hBij.mapsTo hwXY
      rw [hWFix] at hwT
      have hSub:=other_adjacent_gap_in_opposite_side hd hc hXY hy1 hTarget hY1 hMove
      have hWOther:=hSub hwT
      rw [←opposite_sector_eq hd c b x y,opposite_sector_compl_closure hd hc hXY.2.2.1 hy1 hXY.1 hXY.2.1] at hWOther
      exact (hWOther (subset_closure hwXY)).elim
  have hNe:phaseAngle A≠phaseAngle C := by
    intro he
    apply hNotFixed A hG.1
    rw [he]
    exact hCimg.trans he
  have hSub:=other_adjacent_gap_in_opposite_side hd hc hG hB1 hCrit hD1 hNe
  have hwO:=hSub hwC
  rw [←opposite_sector_eq hd c b A B,opposite_sector_compl_closure hd hc hG.2.2.1 hB1 hG.1 hG.2.1] at hwO
  exact ⟨hwC,fun hwA=>hwO (subset_closure hwA)⟩

end GeneralMultibrot.ActualFixedPointsCriticalGap
