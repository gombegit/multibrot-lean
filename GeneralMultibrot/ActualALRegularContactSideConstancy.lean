/-
Between consecutive exact contact branches, the actual joint open
path block avoids every true contour. Its preconnected image remains
in one real open island, or in the actual exterior throughout.
The continuous contact branch itself retains its literal closed-island
label on the whole compact transverse block.
-/
module
public import GeneralMultibrot.RouteOrderA
@[expose] public section
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualALRegularContactSideConstancy
set_option maxHeartbeats 1000000
set_option Elab.async false

/-- The exact no-contact portion of the joint path image cannot change
between an island interior and its exterior without hitting that
island's true boundary. -/
theorem actual_between_contact_same_side {ι:Type}{A:Arch ℂ ι}
    {S:Set ℂ}(hS:IsPreconnected S)
    (hNo:∀z∈S,∀i,z∉A.isle i\A.intr i):
    (∀z∈S,∀i,z∉A.isle i)∨∃i,S⊆A.intr i:=by
  by_cases h:∃z∈S,∃i,z∈A.isle i
  · obtain ⟨z,hz,i,hi⟩:=h
    have hin:z∈A.intr i:=by
      by_contra hn
      exact hNo z hz i ⟨hi,hn⟩
    have hCover:S⊆A.intr i∪(A.isle i)ᶜ:=by
      intro w hw
      by_cases hwi:w∈A.isle i
      · refine Or.inl ?_
        by_contra hn
        exact hNo w hw i ⟨hwi,hn⟩
      · exact Or.inr hwi
    have hDis:Disjoint (A.intr i) (A.isle i)ᶜ:=disjoint_left.2
      (fun _ hI hO=>hO (A.sub i hI))
    exact Or.inr ⟨i,hS.subset_left_of_subset_union (A.io i)
      (A.closed i).isOpen_compl hDis hCover ⟨z,hz,hin⟩⟩
  · refine Or.inl ?_
    intro z hz i hi
    exact h ⟨z,hz,i,hi⟩

/-- Contact endpoints on the actual disjoint closed islands retain
their label along the entire connected contact branch; finitely many
closed island labels cannot switch continuously. -/
theorem actual_contact_closed_island_constant {ι:Type}{A:Arch ℂ ι}
    {S:Set ℂ}(hS:IsPreconnected S)
    (hAll:∀z∈S,∃i,z∈A.isle i)
    {i:ι}(hMeet:(S∩A.isle i).Nonempty):
    S⊆A.isle i:=by
  letI:=A.fin
  let W:Set ℂ:=⋃j:{j:ι//j≠i},A.isle j.val
  have hW:IsClosed W:=isClosed_iUnion_of_finite fun j=>A.closed j.val
  have hDis:Disjoint (A.isle i) W:=by
    apply disjoint_left.2
    intro z hz hw
    obtain ⟨j,hj⟩:=mem_iUnion.1 hw
    exact j.property (A.disj j.val i z hj hz)
  intro z hz
  by_contra hzi
  have hCover:S⊆Wᶜ∪(A.isle i)ᶜ:=by
    intro x hx
    by_cases hxI:x∈A.isle i
    · exact Or.inl (fun hxW=>disjoint_left.1 hDis hxI hxW)
    · exact Or.inr hxI
  obtain ⟨v,hv,hvi⟩:=hMeet
  have hOne:(S∩Wᶜ).Nonempty:=⟨v,hv,fun hW=>disjoint_left.1 hDis hvi hW⟩
  have hTwo:(S∩(A.isle i)ᶜ).Nonempty:=⟨z,hz,hzi⟩
  obtain ⟨w,hw,hwo,hwi⟩:=hS Wᶜ (A.isle i)ᶜ hW.isOpen_compl
    (A.closed i).isOpen_compl hCover hOne hTwo
  obtain ⟨j,hj⟩:=hAll w hw
  by_cases hji:j=i
  · exact hwi (hji ▸ hj)
  · exact hwo (mem_iUnion.2 ⟨⟨j,hji⟩,hj⟩)

end GeneralMultibrot.ActualALRegularContactSideConstancy
