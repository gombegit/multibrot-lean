/-
Private GeneralMultibrot research development.
Finite disjoint physical ray-pair strip decomposition. The topological
assertion is derived once exact boundary pairs have been verified; no
assumption that general intersections of connected domains remain
connected is used.
-/
module
public import GeneralMultibrot.ActualStarCellRefinement
public import GeneralMultibrot.ActualOldGateArc

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualStarCellIntersection GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualStarCellRefinement GeneralMultibrot.ActualOldGateArc
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualFiniteStripCells
set_option maxHeartbeats 1800000

/-- With a connected unbounded common outer cut, components determined
by finitely many other pairwise disjoint closed cuts are exactly the
intersection of the individual component conditions. -/
theorem finite_joined_cut_components {ι : Type*} [DecidableEq ι]
    {O : Set ℂ} (hO : IsClosed O) (hOc : IsPreconnected O) (hOu : ¬IsBounded O)
    {G : ι→Set ℂ} (hG : ∀ i,IsClosed (G i))
    (hDis : Pairwise (fun i j=>Disjoint (G i) (G j))) (I : Finset ι) (a z : ℂ) :
    z∈connectedComponentIn (O∪⋃ i∈(I:Set ι),G i)ᶜ a ↔
      z∈connectedComponentIn Oᶜ a ∧
      ∀ i∈I,z∈connectedComponentIn (O∪G i)ᶜ a := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    let P := O∪⋃ i∈(I:Set ι),G i
    let Q := O∪G j
    have hP : IsClosed P := hO.union (I.finite_toSet.isClosed_biUnion fun i _=>hG i)
    have hQ : IsClosed Q := hO.union (hG j)
    have hD : Disjoint (⋃ i∈(I:Set ι),G i) (G j) := by
      refine Set.disjoint_left.2 ?_
      intro w hw hwj
      obtain ⟨i,hi,hwi⟩ := mem_iUnion₂.1 hw
      have hij : i≠j := fun h=>hj (h ▸ hi)
      exact Set.disjoint_left.1 (hDis hij) hwi hwj
    have hI : P∩Q=O := by
      change (O∪⋃ i∈(I:Set ι),G i)∩(O∪G j)=O
      rw [←union_inter_distrib_left,disjoint_iff_inter_eq_empty.1 hD,union_empty]
    have hU : O∪⋃ i∈((insert j I:Finset ι):Set ι),G i=P∪Q := by
      ext w;change (w∈O∨w∈⋃ i∈((insert j I:Finset ι):Set ι),G i) ↔
        ((w∈O∨w∈⋃ i∈(I:Set ι),G i)∨(w∈O∨w∈G j))
      simp only [mem_iUnion,Finset.coe_insert,mem_insert_iff]
      constructor
      · rintro (ho|⟨i,(rfl|hi),hw⟩)
        · exact Or.inl (Or.inl ho)
        · exact Or.inr (Or.inr hw)
        · exact Or.inl (Or.inr ⟨i,hi,hw⟩)
      · rintro ((h|⟨i,hi,hw⟩)|(h|hw))
        · exact Or.inl h
        · exact Or.inr ⟨i,Or.inr hi,hw⟩
        · exact Or.inl h
        · exact Or.inr ⟨j,Or.inl rfl,hw⟩
    rw [hU,component_union_iff hP hQ (by rw [hI];exact hOc) (by rw [hI];exact hOu)]
    change (z∈connectedComponentIn (O∪⋃ i∈(I:Set ι),G i)ᶜ a ∧
      z∈connectedComponentIn (O∪G j)ᶜ a) ↔ _
    rw [ih]
    simp only [Finset.forall_mem_insert]
    tauto

/-- Truncated chosen sector is exactly its real component off the
paired ray cut and the exterior equipotential cap. -/
theorem actual_truncated_pair_component {d : ℕ} (hd : 2≤d) {c y : ℂ}
    (hc : c∈multibrotSet d) {A B H : ℝ} (hAB : A<B) (hB1 : B<A+1) (hH : 0<H)
    (hA : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y))
    (hB : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y)) {a : ℂ}
    (ha : a∈connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
        (physicalStrip hd c (1,(A+B)/2))) (haH : greenPotential d c a<H) :
    connectedComponentIn (outer d c H∪actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ a =
      connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
        (physicalStrip hd c (1,(A+B)/2))∩{z | greenPotential d c z<H} := by
  let G := actualClosedRay hd c A y∪actualClosedRay hd c B y
  let S := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let O := outer d c H
  let U := connectedComponentIn (O∪G)ᶜ a
  rw [union_assoc]
  have hD : IsPreconnected (S∩{z|greenPotential d c z<H}) :=
    actual_truncated_left_sector_preconnected hd hc hAB hB1 hH hA hB
  have hSub : S∩{z|greenPotential d c z<H}⊆(O∪G)ᶜ := by
    rintro z ⟨hz,hzH⟩ (h|h)
    · exact (not_le_of_gt hzH) (show H≤greenPotential d c z from h)
    · exact connectedComponentIn_subset _ _ hz h
  have haU : a∈U := mem_connectedComponentIn (hSub ⟨ha,haH⟩)
  apply subset_antisymm
  · intro z hz
    have hm : U⊆Gᶜ := fun w hw hwG=>connectedComponentIn_subset _ _ hw (Or.inr hwG)
    refine ⟨?_,by
      change greenPotential d c z<H
      exact lt_of_not_ge (fun he=>connectedComponentIn_subset _ _ hz (Or.inl (show z∈O from he)))⟩
    change z∈S
    change z∈connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
    rw [connectedComponentIn_eq ha]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn haU hm hz
  · exact hD.subset_connectedComponentIn ⟨ha,haH⟩ hSub

/-- Once the exact finite physical boundary pairs of a strip W are
proved, this is the genuine finite excluded-side decomposition. It
applies to every intermediate residue, independently of whether the
full-return survivor formula holds there. -/
theorem actual_strip_by_boundary_pairs {d p : ℕ} (hd : 2≤d) (hp : 0<p) {c : ℂ}
    (hc : c∈multibrotSet d) {H : ℝ} (hH : 0<H)
    {A B : Fin p→ℝ} {y : Fin p→ℂ}
    (hAB : ∀ i,A i<B i) (hB1 : ∀ i,B i<A i+1)
    (hA : ∀ i,Tendsto (fun t=>physicalStrip hd c (t,A i)) (𝓝[>] 0) (𝓝 (y i)))
    (hB : ∀ i,Tendsto (fun t=>physicalStrip hd c (t,B i)) (𝓝[>] 0) (𝓝 (y i)))
    (hDis : Pairwise fun i j=>Disjoint
      (actualClosedRay hd c (A i) (y i)∪actualClosedRay hd c (B i) (y i))
      (actualClosedRay hd c (A j) (y j)∪actualClosedRay hd c (B j) (y j)))
    {W : Set ℂ} (hWo : IsOpen W) (hWc : IsPreconnected W) {a : ℂ} (ha : a∈W)
    (hWH : W⊆{z | greenPotential d c z<H})
    (hWS : ∀ i,W⊆connectedComponentIn
      (actualClosedRay hd c (A i) (y i)∪actualClosedRay hd c (B i) (y i))ᶜ
      (physicalStrip hd c (1,(A i+B i)/2)))
    (hFr : frontier W⊆outer d c H∪⋃ i,
      actualClosedRay hd c (A i) (y i)∪actualClosedRay hd c (B i) (y i)) :
    W={z | greenPotential d c z<H} ∩ ⋂ i,
      connectedComponentIn (actualClosedRay hd c (A i) (y i)∪actualClosedRay hd c (B i) (y i))ᶜ
      (physicalStrip hd c (1,(A i+B i)/2)) := by
  let O := outer d c H
  let G := fun i : Fin p=>actualClosedRay hd c (A i) (y i)∪actualClosedRay hd c (B i) (y i)
  let R := O∪⋃ i,G i
  have hG (i : Fin p) : IsClosed (G i) := (actual_closed_pair_line hd hc (hA i) (hB i)).1
  have hWsub : W⊆Rᶜ := by
    intro z hz h
    rcases h with h|h
    · exact (not_le_of_gt (hWH hz)) (show H≤greenPotential d c z from h)
    · obtain ⟨i,hi⟩ := mem_iUnion.1 h
      exact connectedComponentIn_subset _ _ (hWS i hz) hi
  have hEq : W=connectedComponentIn Rᶜ a :=
    subset_antisymm (hWc.subset_connectedComponentIn ha hWsub)
      (TauCeti.connectedComponentIn_subset_of_frontier_subset ha hFr)
  apply subset_antisymm (fun z hz=>⟨hWH hz,mem_iInter.2 fun i=>hWS i hz⟩)
  intro z hz
  have hComp (i : Fin p) : z∈connectedComponentIn (O∪G i)ᶜ a := by
    have h := actual_truncated_pair_component hd hc (hAB i) (hB1 i) hH (hA i) (hB i) (hWS i ha) (hWH ha)
    change z∈connectedComponentIn (O∪(actualClosedRay hd c (A i) (y i)∪actualClosedRay hd c (B i) (y i)))ᶜ a
    rw [←union_assoc,h]
    exact ⟨mem_iInter.1 hz.2 i,hz.1⟩
  have hOuter : z∈connectedComponentIn Oᶜ a := by
    let i : Fin p := ⟨0,hp⟩
    have h := hComp i
    have ha' : a∈(O∪G i)ᶜ := fun h=>hWsub ha (by rcases h with h|h;exact Or.inl h;exact Or.inr (mem_iUnion_of_mem i h))
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ha') ((connectedComponentIn_subset _ _).trans
        (compl_subset_compl.2 subset_union_left)) h
  have h := (finite_joined_cut_components (outer_isClosed hd c H) (outer_preconnected hd hc hH)
    (outer_unbounded hd hc hH) hG hDis Finset.univ a z).2 ⟨hOuter,fun i _=>hComp i⟩
  rw [hEq]
  simpa [R,O,G] using h

end GeneralMultibrot.ActualFiniteStripCells
