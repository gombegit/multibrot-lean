/- Degree-neutral literal original old labels from the actual compact
PartTower. No dynamics or holomorphic map is used: whole old
components persist exactly by Q.old_eq. SOURCE-ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily
public import GeneralMultibrot.ActualPrimitivePartTowerExistence
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex
open scoped Classical
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitivePartTowerExistence
namespace GeneralMultibrot.ActualPrimitivePartTowerOldLabels
set_option maxHeartbeats 5000000
variable {F:ℂ→ℂ}{K:Set ℂ}(Q:PartTower F K)
theorem actual_old_step_inj(t:ℕ):Injective (Q.old t):=by
  intro i j he
  by_contra hn
  obtain ⟨z,hz⟩:=(Q.P t).nonempty i
  have heq:(Q.P t).E i=(Q.P t).E j:=(Q.old_eq t i).symm.trans (he ▸ Q.old_eq t j)
  exact disjoint_left.1 ((Q.P t).disj hn) hz (heq ▸ hz)

theorem actual_part_into_top(t N:ℕ)(ht:t≤N):
    ∃e:Fin (Q.P t).n↪Fin (Q.P N).n,∀i,(Q.P N).E (e i)=(Q.P t).E i:=by
  induction N,ht using Nat.le_induction with
  | base=>exact ⟨Function.Embedding.refl _,fun _=>rfl⟩
  | succ n htn ih=>
    obtain ⟨e,he⟩:=ih
    let f:Fin (Q.P n).n↪Fin (Q.P (n+1)).n:=⟨Q.old n,actual_old_step_inj Q n⟩
    exact ⟨e.trans f,fun i=>(Q.old_eq n (e i)).trans (he i)⟩

variable {I:Type} {N:ℕ}(G:I→Set ℂ)(E:I≃Fin (Q.P N).n)
variable (hG:∀i,G i=(Q.P N).E (E i))
def oldLabels (_Q:PartTower F K)(Cs:I→Set ℂ)(t:ℕ):Set I:={i|Cs i⊆core F K t}
include Q E hG in
theorem old_labels_nonempty (i:I):(G i).Nonempty:=(hG i).symm ▸ (Q.P N).nonempty (E i)
include Q E hG in
theorem old_labels_disjoint:Pairwise (Disjoint on G):=by
  intro i j hn
  change Disjoint (G i) (G j)
  rw[hG i,hG j]
  exact (Q.P N).disj (fun h=>hn (E.injective h))

include E hG in
/-- Relabel the actual whole old components as exactly the subset
of top labels whose true compact cores lie in the old core. -/
theorem actual_old_label_equiv(t:ℕ)(ht:t≤N):
    ∃e:↥(oldLabels Q G t)≃Fin (Q.P t).n,∀i,(Q.P t).E (e i)=G i.val:=by
  obtain ⟨L,hL⟩:=actual_part_into_top Q t N ht
  let s : Fin (Q.P t).n → I := fun j=>E.symm (L j)
  have hs:Injective s:=fun i j h=>L.injective (E.symm.injective h)
  have hS(j:Fin (Q.P t).n):G (s j)=(Q.P t).E j:=by
    rw[hG,show E (s j)=L j from E.apply_symm_apply _]
    exact hL j
  let f:Fin (Q.P t).n→↥(oldLabels Q G t):=fun j=>
    ⟨s j,by
      change G (s j)⊆core F K t
      rw[hS j]
      exact (Q.P t).sub j⟩
  have hf:Injective f:=fun i j h=>hs (congrArg Subtype.val h)
  have hSur:Surjective f:=by
    intro i
    obtain ⟨z,hz⟩:=old_labels_nonempty Q G E hG i.val
    have hz':z∈core F K t:=i.property hz
    rw[(Q.P t).actual_whole_union] at hz'
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz'
    have hEq:s j=i.val:=by
      by_contra hn
      exact disjoint_left.1 (old_labels_disjoint Q G E hG hn) ((hS j).symm ▸ hj) hz
    exact ⟨j,Subtype.ext hEq⟩
  let e:Fin (Q.P t).n≃↥(oldLabels Q G t):=Equiv.ofBijective f ⟨hf,hSur⟩
  have heq (i:↥(oldLabels Q G t)):(Q.P t).E (e.symm i)=G i.val:=by
    have h: G (e (e.symm i)).val=(Q.P t).E (e.symm i):=hS _
    rw[e.apply_symm_apply] at h
    exact h.symm
  exact ⟨e.symm,heq⟩
end GeneralMultibrot.ActualPrimitivePartTowerOldLabels
