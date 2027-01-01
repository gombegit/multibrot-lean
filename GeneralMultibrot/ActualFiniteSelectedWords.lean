/- Exact finite indexing of actual selected-digit words and new gaps
up to a finite horizon. -/
module
public import GeneralMultibrot.TopologyCore
@[expose] public section
noncomputable section
open Set
namespace GeneralMultibrot.ActualFiniteSelectedWords
theorem finite_selected_words {α:Type*}{S:Set α}(hS:S.Finite):
    ∀ h:ℕ,{w:List α|w.length≤h∧∀i∈w,i∈S}.Finite:=by
  intro h
  induction h with
  | zero=>
    apply (finite_singleton ([]:List α)).subset
    intro w hw
    have hw0:w.length=0:=Nat.eq_zero_of_le_zero hw.1
    exact mem_singleton_iff.2 (List.length_eq_zero_iff.1 hw0)
  | succ h ih=>
    have hF:({[]}:Set (List α)).Finite:=finite_singleton _
    have hG:(⋃i∈S,List.cons i '' {w:List α|w.length≤h∧∀j∈w,j∈S}).Finite:=
      hS.biUnion (fun i _=>ih.image (List.cons i))
    apply (hF.union hG).subset
    intro w hw
    cases w with
    | nil=>exact Or.inl rfl
    | cons i w=>
      right
      have hi:i∈S:=hw.2 i (by simp)
      have hw':w∈{w:List α|w.length≤h∧∀j∈w,j∈S}:=
        ⟨by simpa using hw.1,fun j hj=>hw.2 j (List.mem_cons_of_mem i hj)⟩
      exact mem_iUnion₂.2 ⟨i,hi,w,hw',rfl⟩

theorem finite_gap_indices {α:Type*}{S:Set α}(hS:S.Finite)(h:ℕ):
    {p:List α×α×α|p.1.length+1≤h∧(∀k∈p.1,k∈S)∧p.2.1∈S∧p.2.2∈S}.Finite:=by
  apply ((finite_selected_words hS h).prod (hS.prod hS)).subset
  intro p hp
  exact ⟨⟨(Nat.le_succ _).trans hp.1,hp.2.1⟩,hp.2.2.1,hp.2.2.2⟩

end GeneralMultibrot.ActualFiniteSelectedWords
