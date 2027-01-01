/-
Private general-degree Multibrot.
AL §6.1 finite-set exhaustion with complete lists of successor pieces.
Unlike a single-successor directed relation, this keeps every nontrivial
piece of one witness path in the surviving set; empty lists are permitted.
-/
module
public import GeneralMultibrot.CanonicalWideClassStabilization

@[expose] public section
open Set Function
namespace GeneralMultibrot.CanonicalIdeal

variable {σ : Type*} [DecidableEq σ] (Realizes : σ→Finset σ→Prop)

/-- A class survives in S exactly if a single genuine realization has
all its nontrivial, non-hop piece classes in S. -/
noncomputable def fullPrune (S : Finset σ) : Finset σ := by
  classical
  exact S.filter fun x=>∃ T⊆S,Realizes x T

lemma fullPrune_mem {S : Finset σ} {x : σ} :
    x∈fullPrune Realizes S ↔ x∈S ∧ ∃ T⊆S,Realizes x T := by
  classical
  exact Finset.mem_filter

lemma fullPrune_subset (S : Finset σ) : fullPrune Realizes S⊆S :=
  fun x hx=>((fullPrune_mem Realizes).mp hx).1

lemma fullPrune_monotone {S T : Finset σ} (h : S⊆T) :
    fullPrune Realizes S⊆fullPrune Realizes T := by
  intro x hx
  obtain ⟨hx,U,hU,hRU⟩ := (fullPrune_mem Realizes).mp hx
  exact (fullPrune_mem Realizes).mpr ⟨h hx,U,hU.trans h,hRU⟩

lemma fullPrune_iter_step (S : Finset σ) (k : ℕ) :
    (fullPrune Realizes)^[k+1] S⊆(fullPrune Realizes)^[k] S := by
  rw [Function.iterate_succ_apply']
  exact fullPrune_subset Realizes _

lemma fullPrune_stable_after {S : Finset σ} {k : ℕ}
    (h : (fullPrune Realizes)^[k+1] S=(fullPrune Realizes)^[k] S) :
    ∀ l≥k,(fullPrune Realizes)^[l] S=(fullPrune Realizes)^[k] S := by
  intro l hl
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show k+(t+1)=k+t+1 by omega,Function.iterate_succ_apply',ih (by omega),
      ← Function.iterate_succ_apply' (fullPrune Realizes) k S,h]

/-- There are at most |S| strict deletions. -/
theorem fullPrune_fixed_by_card (S : Finset σ) :
    (fullPrune Realizes)^[S.card+1] S=(fullPrune Realizes)^[S.card] S := by
  classical
  have strict_cost : ∀ k,(fullPrune Realizes)^[k+1] S≠(fullPrune Realizes)^[k] S→
      ((fullPrune Realizes)^[k] S).card+k≤S.card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hn
      have hp : (fullPrune Realizes)^[k+1] S≠(fullPrune Realizes)^[k] S := by
        intro he
        apply hn
        rw [Function.iterate_succ_apply' (fullPrune Realizes) (k+1) S,he,
          ← Function.iterate_succ_apply' (fullPrune Realizes) k S,he]
      have hs := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fullPrune_iter_step Realizes S k,hp⟩)
      have h := ih hp
      omega
  by_contra! he
  have h := strict_cost S.card he
  have hc : ((fullPrune Realizes)^[S.card] S).card=0 := by omega
  have hemp := Finset.card_eq_zero.mp hc
  apply he
  rw [Function.iterate_succ_apply',hemp]
  exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx=>by simpa using fullPrune_subset Realizes ∅ hx

/-- Genuine finite invariant classes, with one realization for each class
and ALL of its successors surviving. The actual path witnesses may differ
at different times; only the one finite class list must be common. -/
theorem all_early_pieces_in_full_invariant (S : Finset σ) (N : ℕ)
    (X : ℕ→Finset σ) (hS : ∀ t≤N,X t⊆S)
    (hnext : ∀ t<N,∀ x∈X t,∃ T⊆X (t+1),Realizes x T) :
    ∃ A⊆S,(∀ x∈A,∃ T⊆A,Realizes x T) ∧ ∀ t,t+S.card≤N→X t⊆A := by
  let A := (fullPrune Realizes)^[S.card] S
  have hA : fullPrune Realizes A=A := by
    dsimp [A]
    rw [← Function.iterate_succ_apply' (fullPrune Realizes) S.card S]
    exact fullPrune_fixed_by_card Realizes S
  have hsubset : ∀ k,(fullPrune Realizes)^[k] S⊆S := by
    intro k; induction k with
    | zero => exact Finset.Subset.refl _
    | succ k ih => exact (fullPrune_iter_step Realizes S k).trans ih
  have step : ∀ k t,t+k≤N→X t⊆(fullPrune Realizes)^[k] S := by
    intro k
    induction k with
    | zero => intro t ht; simpa using hS t (by omega)
    | succ k ih =>
      intro t ht x hx
      obtain ⟨T,hT,hRT⟩ := hnext t (by omega) x hx
      rw [Function.iterate_succ_apply']
      exact (fullPrune_mem Realizes).mpr ⟨ih t (by omega) hx,T,hT.trans (ih (t+1) (by omega)),hRT⟩
  refine ⟨A,hsubset _,fun x hx=>?_,fun t ht=>step _ t ht⟩
  have : x∈fullPrune Realizes A := by rw [hA]; exact hx
  exact ((fullPrune_mem Realizes).mp this).2

end GeneralMultibrot.CanonicalIdeal
