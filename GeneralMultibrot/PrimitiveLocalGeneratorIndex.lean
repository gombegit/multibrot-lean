/-
SPDX-License-Identifier: Apache-2.0
Actual finite index bookkeeping for chosen local monodromy generator
sets at a common sheet base, with the source Base.card_idx bound and
exact local generated subgroups. No arbitrary extra loop is inserted.
-/
module
public import GeneralMultibrot.PrimitiveActualLocalMonodromy
public import GeneralMultibrot.PrimitiveQuantitative

@[expose] public section
open Set Function
open scoped Classical Finset
namespace GeneralMultibrot.PrimitiveLocalGeneratorIndex
noncomputable section

variable {S : Type} {p τ : ℕ} [NeZero p]
variable (L : ZMod p→Finset (Equiv.Perm S))

/-- Each actual chosen local generator is tagged by its marked island;
there are exactly as many indices as this finite dependent sum. -/
abbrev Tagged := Σ i : ZMod p, ↥(L i)
def taggedEquiv : Tagged L ≃ Fin (Fintype.card (Tagged L)) := Fintype.equivFin _
def nc : ℕ := Fintype.card (Tagged L)
def idx (k : ℕ) : ZMod p := if h : k<nc L then ((taggedEquiv L).symm ⟨k,h⟩).1 else 0
def loop (k : ℕ) : Equiv.Perm S :=
  if h : k<nc L then ((taggedEquiv L).symm ⟨k,h⟩).2.val else 1

lemma idx_of_lt {k : ℕ} (hk : k<nc L) :
    idx L k=((taggedEquiv L).symm ⟨k,hk⟩).1 := dif_pos hk

lemma loop_of_lt {k : ℕ} (hk : k<nc L) :
    loop L k=((taggedEquiv L).symm ⟨k,hk⟩).2.val := dif_pos hk

/-- Exact finite set of indexed loop permutations belonging to each
actual local group. Thus the source local subgroup is its actual
monodromy subgroup. -/
theorem local_image (i : ZMod p) :
    loop L '' {k | k<nc L ∧ idx L k=i} = (L i : Set (Equiv.Perm S)) := by
  ext g
  constructor
  · rintro ⟨k,⟨hk,hi⟩,rfl⟩
    rw [idx_of_lt L hk] at hi
    rw [loop_of_lt L hk]
    have hm := ((taggedEquiv L).symm ⟨k,hk⟩).2.property
    let g : Equiv.Perm S := ((taggedEquiv L).symm ⟨k,hk⟩).2.val
    exact (congrArg (fun r : Finset (Equiv.Perm S)=>g∈r) (congrArg L hi)).mp hm
  · intro hg
    let a : Tagged L := ⟨i,⟨g,hg⟩⟩
    let k : Fin (nc L) := taggedEquiv L a
    have hk : k.val<nc L := k.2
    refine ⟨k.val,⟨hk,?_⟩,?_⟩
    · rw [idx_of_lt L hk]
      change ((taggedEquiv L).symm k).1=i
      rw [show (taggedEquiv L).symm k=a from (taggedEquiv L).symm_apply_apply a]
    · rw [loop_of_lt L hk]
      change ((taggedEquiv L).symm k).2.val=g
      rw [show (taggedEquiv L).symm k=a from (taggedEquiv L).symm_apply_apply a]

/-- No repeated generator within one tagged local island. -/
lemma loop_inj_local (i : ZMod p) :
    InjOn (loop L) {k | k<nc L ∧ idx L k=i} := by
  rintro k ⟨hk,hi⟩ l ⟨hl,hj⟩ he
  rw [idx_of_lt L hk] at hi
  rw [idx_of_lt L hl] at hj
  rw [loop_of_lt L hk,loop_of_lt L hl] at he
  let a := (taggedEquiv L).symm ⟨k,hk⟩
  let b := (taggedEquiv L).symm ⟨l,hl⟩
  have hab : a=b := by
    change a.1=i at hi
    change b.1=i at hj
    change a.2.val=b.2.val at he
    have hIdx : a.1=b.1 := hi.trans hj.symm
    apply Sigma.ext hIdx
    exact (Subtype.heq_iff_coe_eq (fun z=>by rw [hIdx])).2 he
  exact congrArg Fin.val ((taggedEquiv L).symm.injective hab)

theorem card_idx_actual (hL : ∀ i,(L i).card≤τ) (i : ZMod p) :
    #{k∈Finset.range (nc L) | idx L k=i} ≤ τ := by
  let r := (Finset.range (nc L)).filter fun k=>idx L k=i
  have hset : (↑r:Set ℕ)={k | k<nc L∧idx L k=i} := by ext k;simp [r]
  have hI : InjOn (loop L) (↑r:Set ℕ) := hset.symm ▸ loop_inj_local L i
  have him : r.image (loop L) = L i := by
    apply Finset.coe_injective
    rw [Finset.coe_image,hset,local_image]
  have hc : (r.image (loop L)).card=r.card := Finset.card_image_of_injOn hI
  exact (hc.symm.trans (congrArg Finset.card him)).le.trans (hL i)

theorem loop_mem_global (G : Subgroup (Equiv.Perm S))
    (hL : ∀ i,∀ g∈L i,g∈G) {k : ℕ} (hk : k<nc L) : loop L k∈G := by
  rw [loop_of_lt L hk]
  exact hL _ _ ((taggedEquiv L).symm ⟨k,hk⟩).2.property

end
end GeneralMultibrot.PrimitiveLocalGeneratorIndex
