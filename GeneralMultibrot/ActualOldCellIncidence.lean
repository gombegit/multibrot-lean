/-
Private GeneralMultibrot research development.
Actual old vertex incidence under one physical new-star refinement.
-/
module
public import GeneralMultibrot.ActualStarCellRefinement

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualStarCellRefinement GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualOldCellIncidence
set_option maxHeartbeats 1800000

/-- Every adjacent older vertex inherited by a refined cell belongs to
the former cell frontier and to the actual new single-star sector. -/
theorem old_adjacent_vertex_refines {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ} (hX : X.Finite)
    (hOld : ∀ x∈X,∃ p,ExactPeriodicPoint d c x p ∧ 1<‖cycleMultiplier d c x p‖)
    {x : ℂ} (hx : x∉X) (hNew : ∃ p,ExactPeriodicPoint d c x p ∧ 1<‖cycleMultiplier d c x p‖)
    {H : ℝ} (hH : 0<H) {a y : ℂ} (hy : y∈X)
    (hyF : y∈frontier (cell d hd c (insert x X) H a)) :
    y∈frontier (cell d hd c X H a) ∧ y∈cell d hd c {x} H a := by
  rw [actual_insert_cell_eq hd hc hX hOld hx hNew hH a] at hyF
  obtain ⟨p,hp,hμ⟩ := hOld y hy
  have hY := (full_phases_finite_nonempty hd hc hp hμ).2
  have hyS := star_center_mem hY
  have hyOld : y∈oldCuts d hd c X := mem_iUnion₂.2 ⟨y,hy,hyS⟩
  have hyN : y∉cell d hd c X H a := fun hz=>connectedComponentIn_subset _ _ hz (Or.inl hyOld)
  have hyC : y∈closure (cell d hd c X H a) := closure_mono inter_subset_left hyF.1
  have hyNext : y∈closure (cell d hd c {x} H a) := closure_mono inter_subset_right hyF.1
  refine ⟨⟨hyC,fun h=>hyN (interior_subset h)⟩,?_⟩
  have hClosed : IsClosed (truncatedCuts d hd c {x} H) :=
    (truncatedCuts_closed_connected hd hc (finite_singleton _) (fun y' hy' =>
      (mem_singleton_iff.1 hy').symm ▸ hNew) hH).1
  apply (CutTopology.closure_comp hClosed a hyNext).resolve_right
  intro h
  rcases h with h|h
  · obtain ⟨w,hw,hyW⟩ := mem_iUnion₂.1 h
    have hwx : w=x := mem_singleton_iff.1 hw
    subst w
    exact Set.disjoint_left.1 (star_disjoint hd hc (show y≠x from fun h=>hx (by rwa [←h]))) hyS hyW
  · obtain ⟨u,hu⟩ := hY
    have hyK := (isClosed_filledJuliaSet hd c).frontier_subset
      (landing_mem_boundary hd (globalChart d hd) hc hu.1 hu.2)
    have he : H≤greenPotential d c y := h
    rw [greenPotential_zero_of_mem_filled hd hyK] at he
    exact (not_le_of_gt hH) he

end GeneralMultibrot.ActualOldCellIncidence
