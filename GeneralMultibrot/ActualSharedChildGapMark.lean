/-
Private general-degree Multibrot. A child's distinguished actual raw
strip pair is exactly its global assigned true adjacent gap, not a
separate possible angular sector. Nonempty actual child material
shared by both selects the unique gap modulo whole turns.
-/
module
public import GeneralMultibrot.ActualCompleteRawStrip
public import GeneralMultibrot.ActualGlobalGateCount
public import GeneralMultibrot.ActualHybridAttachmentInjection

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualGlobalGateCount
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.ActualRegularAttachmentSides GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualHybridAttachmentInjection
noncomputable section
namespace GeneralMultibrot.ActualSharedChildGapMark
set_option maxHeartbeats 1000000

/-- Two genuine complete adjacent gaps at one actual vertex that
share any physical point have identical endpoint phases. -/
theorem actual_shared_adjacent_gap_marks_equal {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {A B P Q:ℝ}
    (hAB:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hPQ:NextGap (landingAngles d hd c b) P Q) (hQ1:Q<P+1)
    (hMeet:(inside hd c b A B∩inside hd c b P Q).Nonempty) :
    phaseAngle A=phaseAngle P∧phaseAngle B=phaseAngle Q := by
  have hA:phaseAngle A=phaseAngle P:=by
    by_contra h
    obtain ⟨z,hz⟩:=hMeet
    have hOther:=other_adjacent_gap_in_opposite_side hd hc hAB hB1 hPQ hQ1 h
    have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hAB.1
    have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hAB.2.1
    obtain ⟨_,_,hDis,_,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB.2.2.1 hB1 hAL hBL
    exact disjoint_left.1 hDis hz.1 (hOther hz.2)
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp hA
  have hPQ':NextGap (landingAngles d hd c b) A (Q+k):=by
    rw [hk]
    exact nextGap_shift (fun x hx j=>landingAngles_add_int hx j) hPQ k
  have hB:B=Q+k:=actual_gap_right_unique hAB hPQ'
  exact ⟨hA,by rw [hB,phaseAngle_add_int]⟩

/-- The distinguished true raw strip gap is exactly the assigned
global child gap, by the complete nonempty punctured child material.
This validates the distinction between critical and noncritical
children used by the attachment induction. -/
theorem actual_reserved_strip_gap_is_assigned_child {d m:ℕ} (hd:2≤d) {c b q:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} {C W:Set ℂ}
    (M:MarkedStrip hd c m q A B H C W)
    {j:Fin d} (hb:M.x j=b) (hNe:(C\{b}).Nonempty)
    {P Q:ℝ} (hPQ:NextGap (landingAngles d hd c b) P Q) (hQ1:Q<P+1)
    (hChild:C\{b}⊆inside hd c b P Q) :
    phaseAngle (M.L j)=phaseAngle P∧phaseAngle (M.R j)=phaseAngle Q := by
  have hG:NextGap (landingAngles d hd c b) (M.L j) (M.R j):=hb ▸ (M.pair_gap j).1
  have hW:C\{b}⊆inside hd c b (M.L j) (M.R j):=by
    rw [←hb];exact M.puncture_inward j
  obtain ⟨w,hw⟩:=hNe
  exact actual_shared_adjacent_gap_marks_equal hd hc hG (M.pair_gap j).2 hPQ hQ1 ⟨w,hW hw,hChild hw⟩

/-- Shared true complete adjacent gap material forces exact equality
of the full physical sectors, not only equality of their unit phases. -/
theorem actual_shared_adjacent_gap_sectors_equal {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {A B P Q:ℝ}
    (hAB:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hPQ:NextGap (landingAngles d hd c b) P Q) (hQ1:Q<P+1)
    (hMeet:(inside hd c b A B∩inside hd c b P Q).Nonempty) :
    inside hd c b A B=inside hd c b P Q := by
  have h:=actual_shared_adjacent_gap_marks_equal hd hc hAB hB1 hPQ hQ1 hMeet
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp h.1
  have hPQ':NextGap (landingAngles d hd c b) A (Q+k):=by
    rw [hk];exact nextGap_shift (fun x hx j=>landingAngles_add_int hx j) hPQ k
  have hB:B=Q+k:=actual_gap_right_unique hAB hPQ'
  rw [hk,hB]
  exact inside_shift hd c b P Q k

/-- Actual refined host uses exactly the reserved raw child pair's
physical inward sector. This is the hRawSide field of the integrated
simultaneous finite Phase A refinement. -/
theorem actual_reserved_strip_sector_eq_assigned {d m:ℕ} (hd:2≤d) {c b q:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} {C W:Set ℂ}
    (M:MarkedStrip hd c m q A B H C W)
    {j:Fin d} (hb:M.x j=b) (hNe:(C\{b}).Nonempty)
    {P Q:ℝ} (hPQ:NextGap (landingAngles d hd c b) P Q) (hQ1:Q<P+1)
    (hChild:C\{b}⊆inside hd c b P Q) :
    inside hd c b (M.L j) (M.R j)=inside hd c b P Q := by
  have hG:NextGap (landingAngles d hd c b) (M.L j) (M.R j):=hb ▸ (M.pair_gap j).1
  have hW:C\{b}⊆inside hd c b (M.L j) (M.R j):=by
    rw [←hb];exact M.puncture_inward j
  obtain ⟨w,hw⟩:=hNe
  exact actual_shared_adjacent_gap_sectors_equal hd hc hG (M.pair_gap j).2 hPQ hQ1 ⟨w,hW hw,hChild hw⟩

end GeneralMultibrot.ActualSharedChildGapMark
