/-
Private general-degree Multibrot.
Exact finite physical star refinement: a complete one-star consecutive
sector is itself the corresponding full old-star cell after the
equipotential cutoff. Inserting a new dividing star in its host cell
gives precisely the q physical child cells and no additional cells.
-/
module
public import GeneralMultibrot.ActualSatelliteChildGapAssignment
public import GeneralMultibrot.ActualStarCellRefinement
public import GeneralMultibrot.ActualRawSectorTarget

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualStarCellRefinement
open GeneralMultibrot.ActualConnectedPieceGap GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.ActualCharacteristicGapWidth
noncomputable section
namespace GeneralMultibrot.ActualAdjacentStarCellRefinement
set_option maxHeartbeats 2100000

/-- Every full incident physical ray misses the open adjacent sector. -/
theorem complete_star_avoids_adjacent_sector {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {A B:ℝ}
    (hAB:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1) :
    Disjoint (star d hd c b)
      (connectedComponentIn (actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ
        (physicalStrip hd c (1,(A+B)/2))) := by
  refine disjoint_left.2 ?_
  intro z hz hzU
  obtain ⟨u,hu,hzr⟩:=mem_iUnion₂.1 hz
  obtain ⟨θ,hθ⟩:=exists_real_angle hu.1
  have hθL:θ∈landingAngles d hd c b:=by
    change Tendsto (rayPt _ c (phaseAngle θ)) _ _
    rw [hθ];exact hu.2
  have hDis:=ray_outside_sector_of_angle_exclusion hd hc hAB.2.2.1 hB1 hAB.1 hAB.2.1 hθL
    (fun j=>hAB.2.2.2.2 _ (landingAngles_add_int hθL j))
  have hRay:actualClosedRay hd c θ b=closedRay (chi d hd) c u b:=by rw [closedRay_phase_eq,hθ]
  exact disjoint_left.1 hDis (hRay.symm ▸ hzr) hzU

/-- The true single-star cell is precisely the true truncated adjacent
sector; no unmarked hole or component remains. -/
theorem actual_adjacent_single_star_cell {d:ℕ} (hd:2≤d) {c b z:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} (hH:0<H)
    (hAB:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hz:z∈sectorBelow hd c A B H b) :
    cell d hd c {b} H z=sectorBelow hd c A B H b := by
  let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
  let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let S:=sectorBelow hd c A B H b
  let V:=cell d hd c {b} H z
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hAB.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hAB.2.1
  have hSc:IsPreconnected S:=actual_truncated_left_sector_preconnected hd hc hAB.2.2.1 hB1 hH hAL hBL
  have hSingle:oldCuts d hd c {b}=star d hd c b:=by simp [oldCuts]
  have hCuts:truncatedCuts d hd c {b} H=star d hd c b∪outer d c H:=by rw [truncatedCuts,hSingle]
  have hStar:=complete_star_avoids_adjacent_sector hd hc hAB hB1
  have hSub:S⊆(truncatedCuts d hd c {b} H)ᶜ:=by
    rintro x ⟨hxU,hxG⟩ h
    rw [hCuts] at h
    rcases h with h|h
    · exact disjoint_left.1 hStar h hxU
    · exact not_le_of_gt hxG (show H≤greenPotential d c x from h)
  have hGsub:G⊆star d hd c b:=union_subset (ray_sub_star hd hAB.1) (ray_sub_star hd hAB.2.1)
  have hVsub:V⊆Gᶜ:=by
    intro x hx hxG
    exact connectedComponentIn_subset _ _ hx (hCuts.symm ▸ Or.inl (hGsub hxG))
  have hVU:V⊆U:=by
    have h:=isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hSub hz)) hVsub
    have he:U=connectedComponentIn Gᶜ z:=connectedComponentIn_eq hz.1
    exact Eq.mpr (congrArg (fun T:Set ℂ=>V⊆T) he) h
  have hVlow:V⊆{w|greenPotential d c w<H}:=by
    intro w hw
    change greenPotential d c w<H
    by_contra! e
    have he:w∈outer d c H:=e
    exact connectedComponentIn_subset _ _ hw (hCuts.symm ▸ Or.inr he)
  exact subset_antisymm (fun w hw=>⟨hVU hw,hVlow hw⟩)
    (hSc.subset_connectedComponentIn hz hSub)

/-- Every physical point outside the complete star lies in one actual
adjacent sector. Unlike the connected-filled-piece variant, no
membership of the point in the global filled set is required. -/
theorem actual_point_inside_adjacent_star_sector {d p m:ℕ} (hd:2≤d) (hm:0<m)
    {c b z:ℂ} (hc:c∈multibrotSet d) (hp:ExactPeriodicPoint d c b p)
    (hμ:1<‖cycleMultiplier d c b p‖)
    {a0 b0:ℝ} (ha0:a0∈landingAngles d hd c b) (hb0:b0∈landingAngles d hd c b)
    (hne:phaseAngle a0≠phaseAngle b0) (hPer:(phaseAngle a0)^(d^m)=phaseAngle a0)
    (hz:z∉star d hd c b) :
    ∃ A B:ℝ,NextGap (landingAngles d hd c b) A B ∧ B<A+1 ∧
      z∈connectedComponentIn (actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ
        (physicalStrip hd c (1,(A+B)/2)) := by
  let Θ:=landingAngles d hd c b
  let G:=star d hd c b
  let C:=connectedComponentIn Gᶜ z
  have hFin:=full_phases_finite_nonempty hd hc hp hμ
  have hLine:CutTopology.Line (filledJuliaSet d c) G b:=
    ⟨star_isClosed hd hc hFin.1,star_filled_inter hd hc hFin.2⟩
  obtain ⟨w,hw,hwK⟩:=one_point_cut_component_meets_outside (isCompact_filledJuliaSet hd c) hLine hz
  have hwG:0<greenPotential d c w:=greenPotential_pos_of_not_mem_filled hd hwK
  obtain ⟨v,hv,_,he⟩:=physicalStrip_onto hd hc hwG
  have hvΘ:v.2∉Θ:=by
    intro h
    apply connectedComponentIn_subset _ _ hw
    have he':w=rayPt (chi d hd) c (phaseAngle v.2) v.1:=he.symm.trans (physicalStrip_eq_angle_ray hd c v.2 v.1)
    exact mem_iUnion₂.2 ⟨phaseAngle v.2,⟨norm_phaseAngle _,h⟩,Or.inr ⟨v.1,hv,he'.symm⟩⟩
  let D:ℝ:=(d:ℝ)^m-1
  have hD:0<D:=sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hm.ne')
  have hμ0:cycleMultiplier d c b p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hμ).ne')
  have hLat:∀x∈Θ,∃j:ℤ,x=(j:ℝ)/D:=by
    intro x hx
    have e:=periodic_anchor_forces_every_landing_phase hd hc hp hμ0 hm (norm_phaseAngle a0)
      (norm_phaseAngle x) ha0 hx hPer
    rw [←phaseAngle_pow] at e
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.mp e
    refine ⟨j,(eq_div_iff hD.ne').2 ?_⟩
    dsimp [D];push_cast at hj;linear_combination hj
  obtain ⟨A,B,hAB,hB1,hvθ⟩:=angle_between_consecutive hD hLat
    (fun x hx j=>landingAngles_add_int hx j) ha0 hb0 hne hvΘ
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hAB.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hAB.2.1
  let G':=actualClosedRay hd c A b∪actualClosedRay hd c B b
  let U:=connectedComponentIn G'ᶜ (physicalStrip hd c (1,(A+B)/2))
  obtain ⟨_,_,_,_,hEU,_⟩:=dynamical_ray_pair_two_components hd hc hAB.2.2.1 hB1 hAL hBL
  have hwU:w∈U:=hEU ⟨v,⟨hv,hvθ⟩,he⟩
  have hG':G'⊆G:=union_subset (ray_sub_star hd hAB.1) (ray_sub_star hd hAB.2.1)
  have hCsub:C⊆G'ᶜ:=fun x hx h=>connectedComponentIn_subset _ _ hx (hG' h)
  have hCU:C⊆U:=by
    have h:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hw hCsub
    have e:U=connectedComponentIn G'ᶜ w:=connectedComponentIn_eq hwU
    exact Eq.mpr (congrArg (fun Z:Set ℂ=>C⊆Z) e) h
  exact ⟨A,B,hAB,hB1,hCU (mem_connectedComponentIn hz)⟩

/-- Two complete adjacent gaps with identical initial phase define
the same real physical sector, after integer normalization. -/
theorem actual_adjacent_sector_eq_of_left_phase_eq {d:ℕ} (hd:2≤d) {c b:ℂ}
    {A B L R:ℝ}
    (hAB:NextGap (landingAngles d hd c b) A B) (hLR:NextGap (landingAngles d hd c b) L R)
    (he:phaseAngle A=phaseAngle L) :
    connectedComponentIn (actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ
      (physicalStrip hd c (1,(A+B)/2))=
    connectedComponentIn (actualClosedRay hd c L b∪actualClosedRay hd c R b)ᶜ
      (physicalStrip hd c (1,(L+R)/2)) := by
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp he
  have hGap':NextGap (landingAngles d hd c b) A (R+(k:ℝ)):=by
    have e:=nextGap_shift (fun x hx j=>landingAngles_add_int hx j) hLR k
    rwa [←hk] at e
  have hB:B=R+(k:ℝ):=by
    rcases lt_trichotomy B (R+(k:ℝ)) with h|h|h
    · exact (hGap'.2.2.2.2 B hAB.2.1 ⟨hAB.2.2.1,h⟩).elim
    · exact h
    · exact (hAB.2.2.2.2 _ hGap'.2.1 ⟨hGap'.2.2.1,h⟩).elim
  have hAeq:actualClosedRay hd c A b=actualClosedRay hd c L b:=by rw [closedRay_phase_eq,closedRay_phase_eq,he]
  have hBeq:actualClosedRay hd c B b=actualClosedRay hd c R b:=by
    rw [closedRay_phase_eq,closedRay_phase_eq,hB,phaseAngle_add_int]
  have hMid:physicalStrip hd c (1,(A+B)/2)=physicalStrip hd c (1,(L+R)/2):=by
    rw [hk,hB,show (L+(k:ℝ)+(R+(k:ℝ)))/2=(L+R)/2+k by ring,physical_turn]
  rw [hAeq,hBeq,hMid]

/-- Exact q-way refinement of an old host cell by a true dividing star,
when every full consecutive sector is occupied by a genuine child
point. The true intersections are each a complete new cell, pairwise
disjoint, and their union is the host minus the inserted star. -/
theorem actual_refined_host_partition {d p m q:ℕ}
    (hd:2≤d) (hm:0<m) {c b a:ℂ} (hc:c∈multibrotSet d)
    {X:Set ℂ} (hX:X.Finite)
    (hOld:∀ x∈X,∃ j,ExactPeriodicPoint d c x j∧1<‖cycleMultiplier d c x j‖)
    (hbX:b∉X) (hp:ExactPeriodicPoint d c b p) (hμ:1<‖cycleMultiplier d c b p‖)
    {a0 b0:ℝ} (ha0:a0∈landingAngles d hd c b) (hb0:b0∈landingAngles d hd c b)
    (hne:phaseAngle a0≠phaseAngle b0) (hPer:(phaseAngle a0)^(d^m)=phaseAngle a0)
    {H:ℝ} (hH:0<H)
    {L R:Fin q → ℝ} (hGap:∀i,NextGap (landingAngles d hd c b) (L i) (R i)∧R i<L i+1)
    (hInj:Injective (fun i=>phaseAngle (L i)))
    (hCov:∀θ∈landingAngles d hd c b,∃i,phaseAngle θ=phaseAngle (L i))
    {y:Fin q → ℂ}
    (hy:∀i,y i∈cell d hd c X H a∩sectorBelow hd c (L i) (R i) H b) :
    let Ω:=cell d hd c X H a
    let P:=fun i=>cell d hd c (insert b X) H (y i)
    (∀i,P i=Ω∩sectorBelow hd c (L i) (R i) H b) ∧ Pairwise (fun i j=>Disjoint (P i) (P j)) ∧
      (⋃ i,P i)=Ω\star d hd c b := by
  dsimp only
  let Ω:=cell d hd c X H a
  let P:=fun i=>cell d hd c (insert b X) H (y i)
  have hEq(i:Fin q):P i=Ω∩sectorBelow hd c (L i) (R i) H b:=by
    change cell d hd c (insert b X) H (y i)=Ω∩sectorBelow hd c (L i) (R i) H b
    rw [actual_insert_cell_eq hd hc hX hOld hbX ⟨p,hp,hμ⟩ hH,
      show cell d hd c X H (y i)=Ω from (connectedComponentIn_eq (hy i).1).symm,
      actual_adjacent_single_star_cell hd hc hH (hGap i).1 (hGap i).2 (hy i).2]
  have hDis:Pairwise (fun i j=>Disjoint (P i) (P j)):=by
    intro i j hij
    rw [hEq,hEq]
    let U:=connectedComponentIn (actualClosedRay hd c (L i) b∪actualClosedRay hd c (R i) b)ᶜ
      (physicalStrip hd c (1,(L i+R i)/2))
    let W:=connectedComponentIn (actualClosedRay hd c (L i) b∪actualClosedRay hd c (R i) b)ᶜ
      (physicalStrip hd c (1,(R i+L i+1)/2))
    have hOther:=other_adjacent_gap_in_opposite_side hd hc (hGap i).1 (hGap i).2 (hGap j).1 (hGap j).2
      (fun h=>hij (hInj h))
    have hAL:Tendsto (fun t=>physicalStrip hd c (t,L i)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact (hGap i).1.1
    have hBL:Tendsto (fun t=>physicalStrip hd c (t,R i)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact (hGap i).1.2.1
    have hUW:= (dynamical_ray_pair_two_components hd hc (hGap i).1.2.2.1 (hGap i).2 hAL hBL).2.2.1
    exact disjoint_left.2 fun z hz hz'=>disjoint_left.1 hUW hz.2.1 (hOther hz'.2.1)
  refine ⟨hEq,hDis,?_⟩
  ext z;constructor
  · intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    change z∈P i at hi
    rw [hEq i] at hi
    exact ⟨hi.1,fun h=>disjoint_left.1 (complete_star_avoids_adjacent_sector hd hc (hGap i).1 (hGap i).2) h hi.2.1⟩
  · intro hz
    obtain ⟨A,B,hAB,hB1,hS⟩:=actual_point_inside_adjacent_star_sector hd hm hc hp hμ ha0 hb0 hne hPer hz.2
    obtain ⟨i,hi⟩:=hCov A hAB.1
    have he:=actual_adjacent_sector_eq_of_left_phase_eq hd hAB (hGap i).1 hi
    have hzH:greenPotential d c z<H:=by
      by_contra! h
      exact connectedComponentIn_subset _ _ hz.1 (Or.inr h)
    have hzS:z∈sectorBelow hd c (L i) (R i) H b:=⟨he ▸ hS,hzH⟩
    refine mem_iUnion.2 ⟨i,?_⟩
    change z∈P i
    rw [hEq i]
    exact ⟨hz.1,hzS⟩

end GeneralMultibrot.ActualAdjacentStarCellRefinement
