/-
Private general-degree Multibrot.
Exact neighboring vertices of a globally refined actual star cell:
the new divider is present, and every other adjacent vertex was
an old adjacent vertex of its host. The reserved divider label
adds exactly one to the old-neighbor indexing bound.
-/
module
public import GeneralMultibrot.ActualOldAttachmentRefine
public import GeneralMultibrot.ActualChildCellMaterial

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualOldAttachmentRefine
open GeneralMultibrot.ActualCoLandingPeriod
noncomputable section
namespace GeneralMultibrot.ActualNewCellAdjacency
set_option maxHeartbeats 1400000

/-- Every other newly introduced divider remains outside the closure
of the chosen refined cell, because it lies in a different OPEN old
host. Thus the new boundary-vertex set is exactly old surviving
neighbors plus this cell's own marked new divider. -/
theorem actual_refined_adjacent_vertices {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H)
    {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    {ι:Type*} {a b:ι→ℂ}
    (hbX:∀i,b i∉X)
    (hbHost:∀i,b i∈cell d hd c X H (a i))
    (hDis:Pairwise (fun i j=>Disjoint (cell d hd c X H (a i)) (cell d hd c X H (a j))))
    (ha:∀i,a i∉truncatedCuts d hd c X H)
    {i:ι} {P:Set ℂ}
    (hP:P⊆cell d hd c X H (a i)) (hbF:b i∈frontier P) :
    (X∪range b)∩frontier P=insert (b i) (X∩frontier P) ∧
      X∩frontier P⊆X∩frontier (cell d hd c X H (a i)) := by
  have hClosed:=(truncatedCuts_closed_connected hd hc hX hOld hH).1
  have hO(j:ι):IsOpen (cell d hd c X H (a j)):=hClosed.isOpen_compl.connectedComponentIn
  have hCl:closure P⊆closure (cell d hd c X H (a i)):=closure_mono hP
  refine ⟨?_,?_⟩
  · ext z;constructor
    · rintro ⟨hz,hzF⟩
      rcases hz with h|⟨j,rfl⟩
      · exact Or.inr ⟨h,hzF⟩
      · by_cases e:i=j
        · rw [←e];exact mem_insert _ _
        · exact (disjoint_left.1 ((hDis e).closure_left (hO j)) (hCl hzF.1) (hbHost j)).elim
    · intro hz
      rcases mem_insert_iff.1 hz with rfl|hz
      · exact ⟨Or.inr (mem_range_self i),hbF⟩
      · exact ⟨Or.inl hz.1,hz.2⟩
  · rintro z ⟨hzX,hzF⟩
    have hzStar:z∈oldCuts d hd c X:=by
      obtain ⟨p,hp,hμ⟩:=hOld z hzX
      exact mem_iUnion₂.2 ⟨z,hzX,star_center_mem ((full_phases_finite_nonempty hd hc hp hμ).2)⟩
    have hzNo:z∉cell d hd c X H (a i):=fun e=>connectedComponentIn_subset _ _ e (Or.inl hzStar)
    exact ⟨hzX,⟨hCl hzF.1,fun e=>hzNo (interior_subset e)⟩⟩

/-- Exact cardinal relationship for a new adjacent divider, with no
possibility of double-counting the fresh marked point. -/
theorem card_insert_neighbor_eq_option {S:Set ℂ} {b:ℂ} (hb:b∉S) :
    Nat.card (insert b S:Set ℂ)=Nat.card (Option ↥S) := by
  classical
  let f:Option ↥S→↥(insert b S):=fun v=>match v with
    | none=>⟨b,mem_insert _ _⟩
    | some z=>⟨z.1,mem_insert_of_mem _ z.2⟩
  have hf:Bijective f:=by
    refine ⟨?_,?_⟩
    · intro x y e
      cases x with
      | none=>
        cases y with
        | none=>rfl
        | some z=>
          have h:b=z.1:=congrArg Subtype.val e
          exact (hb (h.symm ▸ z.2)).elim
      | some z=>
        cases y with
        | none=>
          have h:z.1=b:=congrArg Subtype.val e
          exact (hb (h ▸ z.2)).elim
        | some w=>
          have hh:z.1=w.1:=congrArg (fun t:↥(insert b S:Set ℂ)=>(t:ℂ)) e
          exact congrArg some (Subtype.ext hh)
    · intro z
      rcases mem_insert_iff.1 z.2 with h|h
      · exact ⟨none,Subtype.ext h.symm⟩
      · exact ⟨some ⟨z.1,h⟩,Subtype.ext rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

/-- The actual physical cell degree bound follows from an injective
old surviving-label assignment avoiding the new divider's reserved
index. The input labels are on exactly the actual old neighbors. -/
theorem actual_refined_adjacent_count_le_d {d:ℕ} {X P:Set ℂ} {b:ℂ}
    (hX:X.Finite) (hb:b∉X) {Y:Set ℂ}
    (hAdj:Y∩frontier P=insert b (X∩frontier P))
    {σ:↥(X∩frontier P)→Fin d} (hσ:Injective σ) {j:Fin d}
    (hAvoid:∀i,σ i≠j) :
    Nat.card ↥(Y∩frontier P)≤d := by
  letI : Finite ↥(X∩frontier P):=(hX.subset inter_subset_left).to_subtype
  rw [hAdj,card_insert_neighbor_eq_option (show b∉X∩frontier P from fun h=>hb h.1)]
  exact card_new_adjacent_centers_le_degree hσ hAvoid

end GeneralMultibrot.ActualNewCellAdjacency
