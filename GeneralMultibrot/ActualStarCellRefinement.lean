/-
Private GeneralMultibrot research development.
Actual topological one-new-star cell refinement. The old cell labels
are inherited by inclusion; the genuine Janiszewski theorem excludes
unseen extra components in their intersections with new sectors.
-/
module
public import GeneralMultibrot.ActualStarCellIntersection
public import GeneralMultibrot.ActualOldCriticalGate

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualStarCellIntersection
namespace GeneralMultibrot.ActualStarCellRefinement
set_option maxHeartbeats 1800000

theorem outer_unbounded {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {H : ℝ} (hH : 0<H) :
    ¬IsBounded (outer d c H) := by
  intro h
  obtain ⟨R,hR⟩ := h.exists_norm_le
  have hg : Continuous (fun z : ℂ=>greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℂ) R).image hg).isBounded.exists_norm_le
  let t := max H (|C|+1)
  have ht : 0<t := hH.trans_le (le_max_left _ _)
  let z := physicalStrip hd c (t,0)
  have hzG : greenPotential d c z=t := physicalStrip_green hd hc ht
  have hzO : z∈outer d c H := by change H≤greenPotential d c z;rw [hzG];exact le_max_left _ _
  have hzR : z∈closedBall 0 R := mem_closedBall_zero_iff.2 (hR z hzO)
  have he := hC (greenPotential d c z) ⟨z,hzR,rfl⟩
  rw [hzG,Real.norm_of_nonneg ht.le] at he
  linarith [le_max_right H (|C|+1),le_abs_self C]

/-- One extra physical star is connected to the whole closed old-cut
system exactly through the common outer region. Its new cell is the
intersection of the *true* old cell and true single-star sector. -/
theorem actual_insert_cell_eq {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ} (hX : X.Finite)
    (hOld : ∀ x∈X,∃ p,ExactPeriodicPoint d c x p ∧ 1<‖cycleMultiplier d c x p‖)
    {x : ℂ} (hx : x∉X) (hNew : ∃ p,ExactPeriodicPoint d c x p ∧ 1<‖cycleMultiplier d c x p‖)
    {H : ℝ} (hH : 0<H) (a : ℂ) :
    cell d hd c (insert x X) H a =
      cell d hd c X H a ∩ cell d hd c {x} H a := by
  let S := truncatedCuts d hd c X H
  let T := truncatedCuts d hd c {x} H
  let O := outer d c H
  have hSingle : oldCuts d hd c {x}=star d hd c x := by simp [oldCuts]
  have hT : T=star d hd c x∪O := by unfold T truncatedCuts;rw [hSingle]
  have hXx : Disjoint (oldCuts d hd c X) (star d hd c x) := by
    apply Set.disjoint_left.2
    intro z hzX hzx
    obtain ⟨y,hy,hzy⟩ := mem_iUnion₂.1 hzX
    exact Set.disjoint_left.1 (star_disjoint hd hc (show y≠x from fun he=>hx (by rwa [←he]))) hzy hzx
  have hI : S∩T=O := by
    rw [hT];change (oldCuts d hd c X∪O)∩(star d hd c x∪O)=O
    rw [←inter_union_distrib_right,disjoint_iff_inter_eq_empty.1 hXx,empty_union]
  have hST : truncatedCuts d hd c (insert x X) H=S∪T := by
    rw [hT]
    ext z
    change (z∈oldCuts d hd c (insert x X)∨z∈O) ↔
      (z∈oldCuts d hd c X∨z∈O)∨z∈star d hd c x∨z∈O
    simp only [oldCuts,mem_iUnion,mem_insert_iff]
    constructor
    · rintro (⟨y,(rfl|hy),hz⟩|h)
      · exact Or.inr (Or.inl hz)
      · exact Or.inl (Or.inl ⟨y,hy,hz⟩)
      · exact Or.inl (Or.inr h)
    · rintro ((⟨y,hy,hz⟩|h)|(hz|h))
      · exact Or.inl ⟨y,Or.inr hy,hz⟩
      · exact Or.inr h
      · exact Or.inl ⟨x,Or.inl rfl,hz⟩
      · exact Or.inr h
  have hSc : IsClosed S := (truncatedCuts_closed_connected hd hc hX hOld hH).1
  have hTc : IsClosed T := (truncatedCuts_closed_connected hd hc (finite_singleton _)
    (fun y hy=> (mem_singleton_iff.1 hy).symm ▸ hNew) hH).1
  ext b
  change b∈connectedComponentIn (truncatedCuts d hd c (insert x X) H)ᶜ a ↔
    b∈connectedComponentIn Sᶜ a ∧ b∈connectedComponentIn Tᶜ a
  rw [hST]
  apply component_union_iff hSc hTc
  · rw [hI];exact outer_preconnected hd hc hH
  · rw [hI];exact outer_unbounded hd hc hH

/-- If a new sector contains a given child bush, there is no further
split after intersection with the containing old cell. In particular
every old-cell/one-star-sector intersection is exactly one new cell,
not merely contained in its closure. -/
theorem actual_refinement_at_bush {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ} (hX : X.Finite)
    (hOld : ∀ x∈X,∃ p,ExactPeriodicPoint d c x p ∧ 1<‖cycleMultiplier d c x p‖)
    {x : ℂ} (hx : x∉X) (hNew : ∃ p,ExactPeriodicPoint d c x p ∧ 1<‖cycleMultiplier d c x p‖)
    {H : ℝ} (hH : 0<H) {a b z : ℂ} {B : Set ℂ}
    (hB : B⊆cell d hd c X H a∩cell d hd c {x} H b)
    (hz : z∈B) :
    cell d hd c (insert x X) H z =
      cell d hd c X H a∩cell d hd c {x} H b := by
  rw [actual_insert_cell_eq hd hc hX hOld hx hNew hH z]
  change connectedComponentIn (truncatedCuts d hd c X H)ᶜ z ∩
    connectedComponentIn (truncatedCuts d hd c {x} H)ᶜ z =
    connectedComponentIn (truncatedCuts d hd c X H)ᶜ a ∩
    connectedComponentIn (truncatedCuts d hd c {x} H)ᶜ b
  rw [←connectedComponentIn_eq (hB hz).1,←connectedComponentIn_eq (hB hz).2]

end GeneralMultibrot.ActualStarCellRefinement
