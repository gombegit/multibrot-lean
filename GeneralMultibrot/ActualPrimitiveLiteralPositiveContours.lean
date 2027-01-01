/- A single actual top positive-contour family is reindexed at every
old level by the literal original-core labels. Retained earlier
contours are therefore the very same physical Jordan disks, not
merely homotopic or independently chosen circles. -/
module
public import GeneralMultibrot.ActualPrimitiveOldLevelRetention
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOldLevelRetention
namespace GeneralMultibrot.ActualPrimitiveLiteralPositiveContours
variable {F:ℂ→ℂ}{K:Set ℂ}(Q:PartTower F K){q N:ℕ}
variable (G W:Fin q→Set ℂ)
variable (hNon:∀i,(G i).Nonempty)(hDis:Pairwise (Disjoint on G))
variable (label:∀t:ℕ,t≤N→Fin (Q.P t).n→Fin q)
variable (hLabel:∀t(ht:t≤N)i,G (label t ht i)=(Q.P t).E i)
include hNon hDis in
theorem actual_top_core_injective:Injective G:=by
  intro i j he
  by_contra hn
  obtain ⟨z,hz⟩:=hNon i
  exact disjoint_left.1 (hDis hn) hz (he ▸ hz)
def contour(t:ℕ)(ht:t≤N)(j:Fin (Q.P t).n):Set ℂ:=W (label t ht j)
include hNon hDis hLabel in
theorem actual_old_top_label(n m:ℕ)(hn:n≤N)(hm:n+m≤N)(j:Fin (Q.P n).n):
    label (n+m) hm (olderAt Q n m j)=label n hn j:=by
  apply actual_top_core_injective G hNon hDis
  rw[hLabel,hLabel,olderAt_eq]
include hNon hDis hLabel in
theorem actual_old_positive_contour(n m:ℕ)(hn:n≤N)(hm:n+m≤N)(j:Fin (Q.P n).n):
    contour Q W label (n+m) hm (olderAt Q n m j)=contour Q W label n hn j:=by
  unfold contour
  rw[actual_old_top_label Q G hNon hDis label hLabel n m hn hm j]
include hNon hDis hLabel in
theorem actual_old_label_iff(n m:ℕ)(hn:n≤N)(hm:n+m≤N)(j:Fin (Q.P (n+m)).n):
    j∈range (olderAt Q n m)↔label (n+m) hm j∈range (label n hn):=by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,(actual_old_top_label Q G hNon hDis label hLabel n m hn hm i).symm⟩
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    have hEq:(Q.P (n+m)).E (olderAt Q n m i)=(Q.P (n+m)).E j:=by
      rw[olderAt_eq,←hLabel n hn,hi,hLabel]
    by_contra hn'
    obtain ⟨z,hz⟩:=(Q.P (n+m)).nonempty (olderAt Q n m i)
    exact disjoint_left.1 ((Q.P (n+m)).disj hn') hz (hEq ▸ hz)
end GeneralMultibrot.ActualPrimitiveLiteralPositiveContours
