/-
Private general-degree Multibrot. AL finite wide-class pruning. A single
finite side-class list supports the actual backward class relation; after
at most its cardinality steps all surviving classes lie in an invariant
set, simultaneously for all earlier times. The bound is structural and
has no absolute iterate-period dependence.
-/
module
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate

@[expose] public section
open Set Function
namespace GeneralMultibrot.CanonicalIdeal

variable {σ : Type*} [DecidableEq σ] (R : σ→σ→Prop)

/-- Discard the wide side classes without a compatible successor. -/
noncomputable def prune (S : Finset σ) : Finset σ := by
  classical
  exact S.filter fun x=>∃ y∈S,R x y

lemma prune_mem {S : Finset σ} {x : σ} : x∈prune R S ↔ x∈S ∧ ∃ y∈S,R x y := by
  classical
  exact Finset.mem_filter
lemma prune_subset (S : Finset σ) : prune R S⊆S := fun x hx=>((prune_mem R).mp hx).1

lemma prune_iter_step (S : Finset σ) (k : ℕ) : (prune R)^[k+1] S⊆(prune R)^[k] S := by
  rw [Function.iterate_succ_apply']
  exact prune_subset R _

lemma prune_stable_after {S : Finset σ} {k : ℕ}
    (h : (prune R)^[k+1] S=(prune R)^[k] S) :
    ∀ l≥k,(prune R)^[l] S=(prune R)^[k] S := by
  intro l hl
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show k+(t+1)=k+t+1 by omega,Function.iterate_succ_apply',ih (by omega),
      ← Function.iterate_succ_apply' (prune R) k S,h]

/-- Each nonstable stage consumes a new class from the finite initial
list. In particular the process is fixed by |S|. -/
theorem prune_fixed_by_card (S : Finset σ) :
    (prune R)^[S.card+1] S=(prune R)^[S.card] S := by
  classical
  have strict_cost : ∀ k, (prune R)^[k+1] S≠(prune R)^[k] S→
      ((prune R)^[k] S).card+k≤S.card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hn
      have hp : (prune R)^[k+1] S≠(prune R)^[k] S := by
        intro he
        apply hn
        rw [Function.iterate_succ_apply' (prune R) (k+1) S,he,← Function.iterate_succ_apply' (prune R) k S,he]
      have hs := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨prune_iter_step R S k,hp⟩)
      have h := ih hp
      omega
  by_contra! he
  have h := strict_cost S.card he
  have hcard : ((prune R)^[S.card] S).card=0 := by omega
  have hemp : (prune R)^[S.card] S=∅ := Finset.card_eq_zero.mp hcard
  apply he
  rw [Function.iterate_succ_apply',hemp]
  exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx=>by simpa using prune_subset R ∅ hx

/-- AL pruning applied simultaneously to the actual nontrivial side
pieces at all levels. If each piece has a compatible successor and every
piece is in the single finite wide-class list, the earlier pieces all lie
in the fixed backward-invariant class set. -/
theorem early_pieces_in_invariant (S : Finset σ) (N : ℕ) (X : ℕ→Finset σ)
    (hS : ∀ t≤N,X t⊆S)
    (hnext : ∀ t<N,∀ x∈X t,∃ y∈X (t+1),R x y) :
    ∃ A⊆S,(∀ x∈A,∃ y∈A,R x y) ∧ ∀ t,t+S.card≤N→X t⊆A := by
  let A := (prune R)^[S.card] S
  have hA : prune R A=A := by dsimp [A]; rw [← Function.iterate_succ_apply' (prune R) S.card S]; exact prune_fixed_by_card R S
  have hsubset : ∀ k,(prune R)^[k] S⊆S := by
    intro k; induction k with
    | zero => exact Finset.Subset.refl _
    | succ k ih => exact (prune_iter_step R S k).trans ih
  have step : ∀ k t,t+k≤N→X t⊆(prune R)^[k] S := by
    intro k
    induction k with
    | zero => intro t ht; simpa using hS t (by omega)
    | succ k ih =>
      intro t ht x hx
      obtain ⟨y,hy,he⟩ := hnext t (by omega) x hx
      rw [Function.iterate_succ_apply']
      exact (prune_mem R).mpr ⟨ih t (by omega) hx,y,ih (t+1) (by omega) hy,he⟩
  refine ⟨A,hsubset _,fun x hx=>?_,fun t ht=>step _ t ht⟩
  have : x∈prune R A := by rw [hA]; exact hx
  exact ((prune_mem R).mp this).2

end GeneralMultibrot.CanonicalIdeal
