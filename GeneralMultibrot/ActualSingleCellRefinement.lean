/-
Private GeneralMultibrot research development.
A new finite marked star refines only the old cell hosting its true
dividing vertex, never any other old cell.
-/
module
public import GeneralMultibrot.ActualStarCellRefinement

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualStarCellRefinement GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalSectorSeparation
namespace GeneralMultibrot.ActualSingleCellRefinement
set_option maxHeartbeats 1800000

theorem star_below_preconnected {d : ℕ} (hd : 2≤d) {c x : ℂ}
    (hc : c∈multibrotSet d) {H : ℝ} (hH : 0<H) :
    IsPreconnected (star d hd c x ∩ {z | greenPotential d c z<H}) := by
  refine isPreconnected_of_forall x ?_
  rintro z ⟨hz,hzH⟩
  obtain ⟨u,hu,hzR⟩ := mem_iUnion₂.1 hz
  let r := rayPt (chi d hd) c u
  let γ := extendLanding r x
  have hcont : Continuous γ := continuous_extendLanding
    (continuousOn_ray hd (globalChart d hd) hc hu.1) hu.2
  have hxK : x∈filledJuliaSet d c := (isClosed_filledJuliaSet hd c).frontier_subset
    (landing_mem_boundary hd (globalChart d hd) hc hu.1 hu.2)
  have hgx := greenPotential_zero_of_mem_filled hd hxK
  have hsub : γ '' Ico (0:ℝ) H⊆star d hd c x∩{z | greenPotential d c z<H} := by
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with h|h
    · subst t
      have he : γ 0=x := by simp [γ,extendLanding]
      rw [he]
      exact ⟨star_center_mem ⟨u,hu⟩,by change greenPotential d c x<H;rw [hgx];exact hH⟩
    · have he : γ t=rayPt (chi d hd) c u t := by simp [γ,r,extendLanding,h]
      rw [he]
      exact ⟨mem_iUnion₂.2 ⟨u,hu,Or.inr ⟨t,h,rfl⟩⟩,by
        change greenPotential d c (rayPt (chi d hd) c u t)<H
        rw [ray_green hd (globalChart d hd) hc hu.1 h];exact ht.2⟩
  refine ⟨γ '' Ico 0 H,hsub,⟨0,⟨le_rfl,hH⟩,by simp [γ,extendLanding]⟩,?_,
    isPreconnected_Ico.image _ hcont.continuousOn⟩
  rcases hzR with he|⟨t,ht,rfl⟩
  · exact ⟨0,⟨le_rfl,hH⟩,by simpa [γ,extendLanding] using (mem_singleton_iff.1 he).symm⟩
  · have htH : t<H := by
      change greenPotential d c (rayPt (chi d hd) c u t)<H at hzH
      rwa [ray_green hd (globalChart d hd) hc hu.1 ht] at hzH
    exact ⟨t,⟨ht.le,htH⟩,by simp [γ,r,extendLanding,show 0<t from ht]⟩

/-- Every positive-height truncated arm at a new dividing point is
inside its containing old cell. -/
theorem new_star_in_its_old_cell {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ} {x : ℂ} (hx : x∉X)
    (hP : (phases d hd c x).Nonempty) {H : ℝ} (hH : 0<H) :
    star d hd c x∩{z | greenPotential d c z<H}⊆cell d hd c X H x := by
  obtain ⟨u,hu⟩ := hP
  have hxK : x∈filledJuliaSet d c := (isClosed_filledJuliaSet hd c).frontier_subset
    (landing_mem_boundary hd (globalChart d hd) hc hu.1 hu.2)
  have hxH : greenPotential d c x<H := by rw [greenPotential_zero_of_mem_filled hd hxK];exact hH
  refine (star_below_preconnected hd hc hH).subset_connectedComponentIn
    ⟨star_center_mem ⟨u,hu⟩,hxH⟩ ?_
  rintro z ⟨hz,hzH⟩ (h|h)
  · obtain ⟨y,hy,hzY⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (star_disjoint hd hc (show x≠y from fun he=>hx (by rwa [he]))) hz hzY
  · exact (not_le_of_gt hzH) (show H≤greenPotential d c z from h)

/-- Other old cells remain unchanged, so all refinement takes place
one actual sector at a time in a single known parent cell. -/
theorem other_old_cell_unchanged {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ} (hX : X.Finite)
    (hOld : ∀ x∈X,∃ p,ExactPeriodicPoint d c x p ∧ 1<‖cycleMultiplier d c x p‖)
    {x : ℂ} (hx : x∉X) (hNew : ∃ p,ExactPeriodicPoint d c x p ∧ 1<‖cycleMultiplier d c x p‖)
    {H : ℝ} (hH : 0<H) {a : ℂ}
    (ha : a∉truncatedCuts d hd c X H)
    (hne : cell d hd c X H a≠cell d hd c X H x) :
    cell d hd c (insert x X) H a=cell d hd c X H a := by
  obtain ⟨p,hp,hμ⟩ := hNew
  have hP := (full_phases_finite_nonempty hd hc hp hμ).2
  have hinc := new_star_in_its_old_cell hd hc hx hP hH
  rw [actual_insert_cell_eq hd hc hX hOld hx ⟨p,hp,hμ⟩ hH]
  apply inter_eq_left.2
  have hAvoid : cell d hd c X H a⊆(truncatedCuts d hd c {x} H)ᶜ := by
    intro z hz h
    have hzH : greenPotential d c z<H := lt_of_not_ge (fun he=>
      connectedComponentIn_subset _ _ hz (Or.inr (show z∈outer d c H from he)))
    rcases h with h|h
    · obtain ⟨y,hy,hzY⟩ := mem_iUnion₂.1 h
      have hyx : y=x := mem_singleton_iff.1 hy
      subst y
      have hz' := hinc ⟨hzY,hzH⟩
      exact hne ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
    · exact (not_le_of_gt hzH) (show H≤greenPotential d c z from h)
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ha) hAvoid

end GeneralMultibrot.ActualSingleCellRefinement
