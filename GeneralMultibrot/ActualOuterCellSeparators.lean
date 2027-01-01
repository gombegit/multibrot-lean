/-
Private general-degree Multibrot. Actual finite-star cells are separated
by true individual ray pairs, and no old star can separate an adjacent
old center from a point in its own open host. Any genuinely separating
new preimage vertex must lie in that same old host. This is the global
topology input for AL3.5 outer growth.
-/
module
public import GeneralMultibrot.ActualSeparatorPullback
public import GeneralMultibrot.ActualStarCellRefinement
public import GeneralMultibrot.ActualAdjacentStarCellRefinement
public import GeneralMultibrot.UnboundedEquipotentialRiemann

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualSeparatorPullback
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualStarCellRefinement GeneralMultibrot.ActualSingleCellRefinement
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
noncomputable section
namespace GeneralMultibrot.ActualOuterCellSeparators
set_option maxHeartbeats 1900000

/-- A genuinely dividing old vertex, with two distinct actual landed
rays and a true positive ray phase period. -/
def DividingMark {d:ℕ} (hd:2≤d) (c x:ℂ):Prop :=
  ∃m>0,∃A B:ℝ,A∈landingAngles d hd c x∧B∈landingAngles d hd c x∧
    phaseAngle A≠phaseAngle B∧(phaseAngle A)^(d^m)=phaseAngle A

/-- Different genuine cells of the finite closed old cut system
are already distinguished by a single old star, without an abstract
planar graph assertion. -/
theorem actual_old_cells_single_star_distinguishes {d:ℕ} (hd:2≤d) {c a b:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (ha:a∉truncatedCuts d hd c X H) (hb:b∉truncatedCuts d hd c X H)
    (hne:b∉cell d hd c X H a) :
    ∃x∈X,b∉cell d hd c {x} H a := by
  induction X,hX using Set.Finite.induction_on with
  | empty=>
    exfalso
    letI : SimplyConnectedSpace {z:ℂ//greenPotential d c z<H}:=(actual_green_sublevel_properties hd hc hH).2.1
    have hGreen: IsConnected {z:ℂ|greenPotential d c z<H}:=isConnected_iff_connectedSpace.2 inferInstance
    have haG:a∈{z:ℂ|greenPotential d c z<H}:=by
      change greenPotential d c a<H
      exact lt_of_not_ge (fun he=>ha (Or.inr he))
    have hbG:b∈{z:ℂ|greenPotential d c z<H}:=by
      change greenPotential d c b<H
      exact lt_of_not_ge (fun he=>hb (Or.inr he))
    apply hne
    change b∈connectedComponentIn (truncatedCuts d hd c ∅ H)ᶜ a
    have e:(truncatedCuts d hd c ∅ H)ᶜ={z:ℂ|greenPotential d c z<H}:=by
      ext z
      simp [truncatedCuts,oldCuts,outer,not_le]
    rw [e]
    exact hGreen.isPreconnected.subset_connectedComponentIn haG subset_rfl hbG
  | @insert x X hx hX ih=>
    have hNew:=hOld x (mem_insert _ _)
    have hOld':∀z∈X,∃p,ExactPeriodicPoint d c z p∧1<‖cycleMultiplier d c z p‖:=fun z hz=>hOld z (mem_insert_of_mem _ hz)
    have hSub:truncatedCuts d hd c X H⊆truncatedCuts d hd c (insert x X) H:=by
      rintro z (hz|hz)
      · exact Or.inl (by
          obtain ⟨w,hw,hzw⟩:=mem_iUnion₂.1 hz
          exact mem_iUnion₂.2 ⟨w,mem_insert_of_mem _ hw,hzw⟩)
      · exact Or.inr hz
    rw [actual_insert_cell_eq hd hc hX hOld' hx hNew hH] at hne
    by_cases he:b∈cell d hd c X H a
    · exact ⟨x,mem_insert _ _,fun hw=>hne ⟨he,hw⟩⟩
    · obtain ⟨w,hw,hb'⟩:=ih hOld' (fun he=>ha (hSub he)) (fun he=>hb (hSub he)) he
      exact ⟨w,mem_insert_of_mem _ hw,hb'⟩

/-- Any two points in distinct actual old cells are separated by two
true rays at one of the actual old centers. -/
theorem actual_old_distinct_cells_ray_separator {d:ℕ} (hd:2≤d) {c a b:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (hDiv:∀x∈X,DividingMark hd c x)
    (ha:a∉truncatedCuts d hd c X H) (hb:b∉truncatedCuts d hd c X H)
    (hne:b∉cell d hd c X H a) :
    ∃x∈X,RaySeparates hd c x a b := by
  obtain ⟨x,hx,hD⟩:=actual_old_cells_single_star_distinguishes hd hc hH hX hOld ha hb hne
  obtain ⟨p,hp,hμ⟩:=hOld x hx
  obtain ⟨m,hm,A0,B0,hA0,hB0,hNe,hPer⟩:=hDiv x hx
  have haNo:a∉star d hd c x:=fun he=>ha (Or.inl (mem_iUnion₂.2 ⟨x,hx,he⟩))
  obtain ⟨A,B,hGap,hB1,haU⟩:=actual_point_inside_adjacent_star_sector hd hm hc hp hμ hA0 hB0 hNe hPer haNo
  have haG:greenPotential d c a<H:=lt_of_not_ge (fun he=>ha (Or.inr he))
  have hbG:greenPotential d c b<H:=lt_of_not_ge (fun he=>hb (Or.inr he))
  have hEq:=actual_adjacent_single_star_cell hd hc hH hGap hB1 ⟨haU,haG⟩
  have hbU:b∉inside hd c x A B:=fun he=>hD (hEq.symm ▸ (show b∈sectorBelow hd c A B H x from ⟨he,hbG⟩))
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hGap.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hGap.2.1
  obtain ⟨_,_,_,hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc hGap.2.2.1 hB1 hAL hBL
  have hbNo:b∉cut hd c x A B:=fun he=>hb (Or.inl (mem_iUnion₂.2 ⟨x,hx,
    (union_subset (ray_sub_star hd hGap.1) (ray_sub_star hd hGap.2.1)) he⟩))
  have hbW:b∈outside hd c x A B:=(hCov.symm ▸ hbNo : b∈inside hd c x A B∪outside hd c x A B).resolve_left hbU
  exact ⟨x,hx,A,B,hGap.2.2.1,hB1,hGap.1,hGap.2.1,haU,hbW⟩

/-- If the open host avoids the separating star and the adjacent
center belongs to its closure, no pair at that star can separate
the adjacent center from a host point. -/
theorem actual_ray_separator_forces_star_in_host {d:ℕ} (hd:2≤d) {c y x w:ℂ}
    (hc:c∈multibrotSet d) {Ω:Set ℂ} (hΩ:IsPreconnected Ω)
    (hxK:x∈filledJuliaSet d c) (hxCl:x∈closure Ω) (hw:w∈Ω)
    (hSep:RaySeparates hd c y x w) : ¬Disjoint Ω (star d hd c y) := by
  obtain ⟨A,B,hAB,hB1,hA,hB,hxU,hwV⟩:=hSep
  intro hNo
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  obtain ⟨_,_,hDis,_,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hSub:Ω⊆(cut hd c y A B)ᶜ:=fun z hz hG=>disjoint_left.1 hNo hz ((union_subset (ray_sub_star hd hA) (ray_sub_star hd hB)) hG)
  have hΩV:Ω⊆outside hd c y A B:=by
    have he:outside hd c y A B=connectedComponentIn (cut hd c y A B)ᶜ w:=connectedComponentIn_eq hwV
    rw [he];exact hΩ.subset_connectedComponentIn hw hSub
  have hxV:x∈closure (outside hd c y A B):=closure_mono hΩV hxCl
  rcases CutTopology.closure_comp hLine.1 _ hxV with h|h
  · exact disjoint_left.1 hDis hxU h
  · exact connectedComponentIn_subset _ _ hxU h

/-- No already old center separates an adjacent old vertex from
a point of its own true old cell. A genuinely new separating vertex
is itself in that host, by the connectedness of its truncated star. -/
theorem actual_separator_vertex_in_own_host {d:ℕ} (hd:2≤d) {c y x w a:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (hxK:x∈filledJuliaSet d c) (hxCl:x∈closure (cell d hd c X H a))
    (hw:w∈cell d hd c X H a) (hSep:RaySeparates hd c y x w) :
    y∉X∧y∈cell d hd c X H a := by
  let Ω:=cell d hd c X H a
  have hNot:=actual_ray_separator_forces_star_in_host hd hc (show IsPreconnected (cell d hd c X H a) from isPreconnected_connectedComponentIn)
    hxK hxCl hw hSep
  have hyX:y∉X:=by
    intro hy
    apply hNot
    refine disjoint_left.2 ?_
    intro z hz hStar
    exact connectedComponentIn_subset _ _ hz (Or.inl (mem_iUnion₂.2 ⟨y,hy,hStar⟩))
  obtain ⟨z,hzΩ,hzS⟩:=not_disjoint_iff_nonempty_inter.1 hNot
  obtain ⟨A,B,hAB,hB1,hA,hB,_,_⟩:=hSep
  have hPh:(phases d hd c y).Nonempty:=⟨phaseAngle A,norm_phaseAngle A,hA⟩
  have hzCap:greenPotential d c z<H:=lt_of_not_ge (fun he=>connectedComponentIn_subset _ _ hzΩ (Or.inr he))
  have hzY:z∈cell d hd c X H y:=new_star_in_its_old_cell hd hc hyX hPh hH ⟨hzS,hzCap⟩
  have hEq:cell d hd c X H y=Ω:=(connectedComponentIn_eq hzY).trans (connectedComponentIn_eq hzΩ).symm
  refine ⟨hyX,?_⟩
  change y∈Ω
  rw [←hEq]
  exact mem_connectedComponentIn (by
    intro he
    rcases he with he|he
    · obtain ⟨v,hv,hvs⟩:=mem_iUnion₂.1 he
      exact disjoint_left.1 (star_disjoint hd hc (show v≠y from fun h=>hyX (h ▸ hv))) hvs (star_center_mem hPh)
    · have hyK: y∈filledJuliaSet d c:=(isClosed_filledJuliaSet hd c).frontier_subset
        (landing_mem_boundary hd (globalChart d hd) hc (norm_phaseAngle A) hA)
      change H≤greenPotential d c y at he
      rw [greenPotential_zero_of_mem_filled hd hyK] at he
      linarith)

end GeneralMultibrot.ActualOuterCellSeparators
