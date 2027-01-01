/- Exact physical original pair classification for S5. In contrast
to the general capacity census, this retains the SAME prescribed
two actual H1 host indices, chooses whole physical consecutive
gaps, and distinguishes neighbours from non-neighbours around the
same actual star. Source-only. -/
module
public import GeneralMultibrot.ActualALInnerRotatedHostSector
public import GeneralMultibrot.ActualPhaseAStarVisits
public import GeneralMultibrot.ActualPhaseAOrbitCellIncidence
public import GeneralMultibrot.ActualHybridAttachmentInjection

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualPhaseAStarAlternation GeneralMultibrot.ActualPhaseAStarVisits
open GeneralMultibrot.ActualPhaseAOrbitCellIncidence GeneralMultibrot.ActualHybridAttachmentInjection
open GeneralMultibrot.ActualOuterCellSeparators GeneralMultibrot.ActualSeparatorPullback
open GeneralMultibrot.ActualALInnerRotatedHostSector GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualALPrescribedHostGapClassification
set_option maxHeartbeats 2500000

/-- ANY two prescribed actual consecutive gaps containing the distinct
incident old hosts have distinct initial phases. This is a pairwise
refinement of the finite capacity census, not another independent
choice of all host gaps. -/
theorem actual_AL_prescribed_host_gaps_distinct {d p:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈RepellingInfinite d){H:ℝ}(hH:0<H){X:Set ℂ}
    {L:LittleReturn d c p}(S:CellSystem hd c H L X)
    (x:↥X)(k l:Fin p)(hkl:k≠l)
    (hk:x.1∈frontier (cell d hd c X H (S.sample k)))
    (hl:x.1∈frontier (cell d hd c X H (S.sample l)))
    {A B P Q:ℝ}(hAB:NextGap (landingAngles d hd c x.1) A B)(hB:B<A+1)
    (hPQ:NextGap (landingAngles d hd c x.1) P Q)
    (hK:cell d hd c X H (S.sample k)⊆inside hd c x.1 A B)
    (hL:cell d hd c X H (S.sample l)⊆inside hd c x.1 P Q):
    phaseAngle A≠phaseAngle P:=by
  intro he
  have hOld:∀v∈X,∃n,ExactPeriodicPoint d c v n∧1<‖cycleMultiplier d c v n‖:=by
    intro v hv
    obtain ⟨n,_,hP⟩:=S.oldPeriods v hv
    exact ⟨n,hP,hc.2.1 _ _ hP.periodic⟩
  obtain ⟨n,_,hxP⟩:=S.oldPeriods x.1 x.2
  have hxK:x.1∈filledJuliaSet d c:=(actual_new_mark_orbit_permutation hd hxP).2.1 ⟨⟨0,hxP.1⟩,rfl⟩
  obtain ⟨a,b,ha,hb,hne⟩:=S.oldDividing x.1 x.2
  have hDiv:DividingMark hd c x.1:=⟨p,k.pos,a,b,ha,hb,hne,(S.oldFullReturn _ x.2).2 a ha⟩
  have hEq:inside hd c x.1 A B=inside hd c x.1 P Q:=
    actual_adjacent_sector_eq_of_left_phase_eq hd hAB hPQ he
  have haK:S.sample k∈cell d hd c X H (S.sample k):=mem_connectedComponentIn (S.sampleFree k)
  have hbL:S.sample l∈cell d hd c X H (S.sample l):=mem_connectedComponentIn (S.sampleFree l)
  obtain ⟨u,v,hu,hv,huL,hvL,hLeft,hRight⟩:=actual_adjacent_cells_separated_at_common_center hd hc.1 hH
    S.oldFinite hOld hDiv x.2 hxK haK hbL (S.disjoint hkl) (frontier_subset_closure hk) (frontier_subset_closure hl)
  have hSep:RaySeparates hd c x.1 (S.sample k) (S.sample l):=
    ⟨u,v,hu,hv,huL,hvL,hLeft haK,hRight hbL⟩
  have hL' : S.sample l ∈ inside hd c x.1 A B := by
    rw [hEq]
    exact hL hbL
  exact raySeparates_not_preconnected hd hc.1 hSep isPreconnected_connectedComponentIn
    (complete_star_avoids_adjacent_sector hd hc.1 hAB hB).symm (hK haK) hL'

/-- Exact normalized real representatives of the two actual
consecutive sectors of the SAME prescribed physical host pair.
The two remaining arcs are nonnegative; equality on either means
neighbour, and both strict means the genuine non-neighbour S5 case. -/
theorem actual_AL_prescribed_host_gap_turn {d p:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈RepellingInfinite d){H:ℝ}(hH:0<H){X:Set ℂ}
    {L:LittleReturn d c p}(S:CellSystem hd c H L X)
    (x:↥X)(k l:Fin p)(hkl:k≠l)
    (hk:x.1∈frontier (cell d hd c X H (S.sample k)))
    (hl:x.1∈frontier (cell d hd c X H (S.sample l))):
    ∃A B P Q:ℝ,
      NextGap (landingAngles d hd c x.1) A B∧NextGap (landingAngles d hd c x.1) P Q∧
      A<B∧B≤P∧P<Q∧Q≤A+1∧
      cell d hd c X H (S.sample k)⊆inside hd c x.1 A B∧
      cell d hd c X H (S.sample l)⊆inside hd c x.1 P Q∧
      (B=P∨Q=A+1∨(B<P∧Q<A+1)):=by
  obtain ⟨A,B,hAB,hB,hK⟩:=actual_state_cell_has_physical_gap hd hc S x k
  obtain ⟨P,Q,hPQ,hQ,hL⟩:=actual_state_cell_has_physical_gap hd hc S x l
  have hNe:=actual_AL_prescribed_host_gaps_distinct hd hc hH S x k l hkl hk hl hAB hB hPQ hK hL
  obtain ⟨n,hn,hn'⟩:=normalize_angle_interval A P
  have hAP:A<P+(n:ℝ):=lt_of_le_of_ne hn (fun he=>hNe ((congrArg phaseAngle he).trans (phaseAngle_add_int P n)))
  have hP' := nextGap_shift (fun u hu n=>landingAngles_add_int hu n) hPQ n
  have hL':cell d hd c X H (S.sample l)⊆inside hd c x.1 (P+n) (Q+n):=by
    rw [inside_shift]
    exact hL
  have hBP:B≤P+(n:ℝ):=by
    by_contra! h
    exact hAB.2.2.2.2 _ hP'.1 ⟨hAP,h⟩
  have hA1:A+1∈landingAngles d hd c x.1:=by simpa only [Int.cast_one] using landingAngles_add_int hAB.1 (1:ℤ)
  have hQA:Q+(n:ℝ)≤A+1:=by
    by_contra! h
    exact hP'.2.2.2.2 _ hA1 ⟨hn',h⟩
  refine ⟨A,B,P+n,Q+n,hAB,hP',hAB.2.2.1,hBP,hP'.2.2.1,hQA,hK,hL',?_⟩
  rcases hBP.eq_or_lt with he|he
  · exact Or.inl he
  rcases hQA.eq_or_lt with hf|hf
  · exact Or.inr (Or.inl hf)
  · exact Or.inr (Or.inr ⟨he,hf⟩)

/-- Exact physical-period divisor and all incident inner host residues
come from the same actual periodic divider, not an auxiliary
finite rotation action. -/
theorem actual_AL_inner_host_period_residue {d p:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈RepellingInfinite d){H:ℝ}{X:Set ℂ}
    {L:LittleReturn d c p}(S:CellSystem hd c H L X)
    (x:↥X)(i k:Fin p)(hx:x.1=(criticalIter d c)^[i.val] S.y)
    (hk:x.1∈frontier (cell d hd c X H (S.sample k))):
    S.oldPeriod∣p∧k.val%S.oldPeriod=i.val%S.oldPeriod:=by
  have hDiv:S.oldPeriod∣p:=by
    rw [show S.oldPeriod=minimalPeriod (criticalIter d c) S.y from S.per.2.symm]
    exact (show IsPeriodicPt (criticalIter d c) p S.y from S.returnFix).minimalPeriod_dvd
  have hEq:orbitPoint d c S.y k.val=orbitPoint d c S.y i.val:=
    (actual_AL_inner_host_center hd hc S i k hx x.2 hk).symm.trans hx
  rw [orbitPoint_mod_period S.per.periodic k.val,orbitPoint_mod_period S.per.periodic i.val] at hEq
  have hj:(k.val%S.oldPeriod)<minimalPeriod (criticalIter d c) S.y:=
    (Nat.mod_lt _ S.per.1).trans_eq S.per.2.symm
  have hi:(i.val%S.oldPeriod)<minimalPeriod (criticalIter d c) S.y:=
    (Nat.mod_lt _ S.per.1).trans_eq S.per.2.symm
  exact ⟨hDiv,(iterate_eq_iterate_iff_of_lt_minimalPeriod hj hi).1 hEq⟩

end GeneralMultibrot.ActualALPrescribedHostGapClassification
