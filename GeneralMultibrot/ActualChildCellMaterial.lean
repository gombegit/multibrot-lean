/-
Private general-degree Multibrot.
Physical marked little-fill material in old-star cells, and exact
inheritance of the boundary/new marked divider. This supplies the
material witness for every genuine child-sector refinement.
-/
module
public import GeneralMultibrot.ActualAdjacentStarCellRefinement
public import GeneralMultibrot.ActualRegularAttachmentSides
public import GeneralMultibrot.ActualOldCellIncidence

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRegularAttachmentSides
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualAdjacentStarCellRefinement
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualFixedPortraitTransitive
noncomputable section
namespace GeneralMultibrot.ActualChildCellMaterial
set_option maxHeartbeats 1800000

/-- A true little filled set in the closure of an actual old cell,
with exactly one marked old contact, has its ENTIRE punctured
material in the open cell. No boundary local connectivity is used. -/
theorem actual_parent_puncture_in_cell {d:ℕ} (hd:2≤d) {c a b:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H)
    {X K:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (hKglob:K⊆filledJuliaSet d c)
    (hKcl:K⊆closure (cell d hd c X H a))
    (hContact:X∩K={b}) :
    K\{b}⊆cell d hd c X H a := by
  have hScl:=(truncatedCuts_closed_connected hd hc hX hOld hH).1
  intro z hz
  have hzCl:=hKcl hz.1
  apply (CutTopology.closure_comp hScl a hzCl).resolve_right
  intro hzCut
  rcases hzCut with h|h
  · have hzX:z∈X:=by
      have e:z∈filledJuliaSet d c∩oldCuts d hd c X:=⟨hKglob hz.1,h⟩
      have hPhase:∀x∈X,(phases d hd c x).Nonempty:=by
        intro x hx;obtain ⟨p,hp,hμ⟩:=hOld x hx
        exact (full_phases_finite_nonempty hd hc hp hμ).2
      rw [oldCuts_filled_inter hd hc hPhase] at e
      exact e
    have e:z∈X∩K:=⟨hzX,hz.1⟩
    rw [hContact] at e
    exact hz.2 e
  · have e:H≤greenPotential d c z:=h
    rw [greenPotential_zero_of_mem_filled hd (hKglob hz.1)] at e
    exact (not_le_of_gt hH) e

/-- A genuine child wholly avoiding the old beta contact has its
marked younger divider and punctured child material in the host.
The exact new adjacent cell therefore has entire punctured child
material inside and the younger marked beta on its frontier. -/
theorem actual_child_puncture_refines_cell {d:ℕ} (hd:2≤d) {c a b oldβ:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H)
    {X K C:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    (hKglob:K⊆filledJuliaSet d c)
    (hKcl:K⊆closure (cell d hd c X H a))
    (hContact:X∩K={oldβ})
    (hCK:C⊆K) (hOldβ:oldβ∉C) (hC:IsPreconnected C) (hb:b∈C) (hne:(C\{b}).Nonempty)
    {A B:ℝ} (hAB:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hInside:C\{b}⊆inside hd c b A B) :
    b∈cell d hd c X H a∧b∉X∧
    C\{b}⊆cell d hd c X H a∩sectorBelow hd c A B H b∧
    b∈frontier (cell d hd c X H a∩sectorBelow hd c A B H b)∧
    C⊆closure (cell d hd c X H a∩sectorBelow hd c A B H b) := by
  let Ω:=cell d hd c X H a
  let P:=Ω∩sectorBelow hd c A B H b
  have hKp:=actual_parent_puncture_in_cell hd hc hH hX hOld hKglob hKcl hContact
  have hCΩ:C⊆Ω:=fun z hz=>hKp ⟨hCK hz,fun he=>hOldβ (he ▸ hz)⟩
  have hbX:b∉X:=by
    intro h
    have e:b∈X∩K:=⟨h,hCK hb⟩
    rw [hContact] at e
    have he:b=oldβ:=e
    exact hOldβ (he ▸ hb)
  have hCP:C\{b}⊆P:=fun z hz=>⟨hCΩ hz.1,hInside hz,by
    change greenPotential d c z<H
    rw [greenPotential_zero_of_mem_filled hd (hKglob (hCK hz.1))];exact hH⟩
  have hbCl:b∈closure P:=closure_mono hCP (closure_puncture_of_connected_nontrivial hC hb hne)
  have hbG:b∈cut hd c b A B:=Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hbP:b∉P:=fun h=>connectedComponentIn_subset _ _ h.2.1 hbG
  have hCcl:C⊆closure P:=fun z hz=>by
    by_cases he:z=b
    · exact he.symm ▸ hbCl
    · exact subset_closure (hCP ⟨hz,he⟩)
  exact ⟨hCΩ hb,hbX,hCP,⟨hbCl,fun h=>hbP (interior_subset h)⟩,hCcl⟩

/-- At a simultaneous refinement, the true child meets the enlarged
old dividing system in exactly its own new marked beta. Distinct
parent bushes never share another parent's actual new divider
(the true little phase incidence supplied by renormalization). -/
theorem actual_new_mark_contact {ι:Type*} {X:Set ℂ} {K:ι→Set ℂ} {b oldβ:ι→ℂ}
    (hOld:∀i,X∩K i={oldβ i})
    (hOther:∀i j,i≠j→b j∉K i)
    {i:ι} {C:Set ℂ} (hCK:C⊆K i) (hOut:oldβ i∉C) (hb:b i∈C) :
    (X∪range b)∩C={b i} := by
  ext z;constructor
  · rintro ⟨h|⟨j,rfl⟩,hz⟩
    · have e:z∈X∩K i:=⟨h,hCK hz⟩
      rw [hOld i] at e
      have he:z=oldβ i:=e
      exact (hOut (he ▸ hz)).elim
    · by_cases he:i=j
      · rw [←he];exact mem_singleton (b i)
      · exact (hOther i j he (hCK hz)).elim
  · intro hz
    have e:z=b i:=hz
    subst z
    exact ⟨Or.inr (mem_range_self i),hb⟩

end GeneralMultibrot.ActualChildCellMaterial
