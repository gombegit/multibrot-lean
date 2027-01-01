/- Actual concrete EndInput from the literal finite marked part
tower. Old end isolation uses Q.old_eq, fine target label uses
the actual inverse e_(t+1), new-hole alternative uses pairwise
disjoint actual center disk partitions. -/
module
public import GeneralMultibrot.ActualPrimitiveAdjacentEndInput
public import GeneralMultibrot.ActualPrimitiveAdjacentTowerData
@[expose] public section
noncomputable section
open Set Topology Function Metric
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveAdjacentTowerData
open GeneralMultibrot.ActualPrimitiveAdjacentEndInput
namespace GeneralMultibrot.ActualPrimitiveMarkedTowerEndInput
set_option maxHeartbeats 2500000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(n:ℕ)
variable (E:Fin (P.P n).n→ℂ≃ₜℂ)(E':Fin (P.P (n+1)).n→ℂ≃ₜℂ)
variable (hE:∀i,(P.P n).E i=disk E i)(hE':∀i,(P.P (n+1)).E i=disk E' i)

include hE in
theorem actual_center_ext_eq:lev F K n=GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery.ext E:=by
  have he:core F K n=⋃i,disk E i:=
    (P.P n).actual_whole_union.trans (iUnion_congr hE)
  exact congrArg (fun S:Set ℂ=>Sᶜ) he

def oldLabel(j:Fin (Q.P n).n):Fin (P.P n).n:=(M.e n).symm j
def fineLabel(j:Fin (Q.P n).n):Fin (P.P (n+1)).n:=(M.e (n+1)).symm (Q.old n j)

include hE hE' in
theorem actual_fine_case(j:Fin (Q.P n).n):
    (∃i,(P.P (n+1)).E (fineLabel M n j)=disk E i)∨
      ∃A:ℂ≃ₜℂ,∃r>0,(P.P (n+1)).E (fineLabel M n j)⊆A ''ball 0 r∧A ''ball 0 r⊆ext E:=by
  by_cases h:∃i,(P.P (n+1)).E (fineLabel M n j)=disk E i
  · exact Or.inl h
  · right
    let k:=fineLabel M n j
    have hne(i:Fin (P.P n).n):k≠P.old n i:=by
      intro he
      apply h
      exact ⟨i,by rw [show fineLabel M n j=k from rfl,he,P.old_eq n i,hE i]⟩
    have hDis(i:Fin (P.P n).n):Disjoint (E' k ''closedBall (0:ℂ) 1) (disk E i):=by
      change Disjoint (disk E' k) (disk E i)
      rw [←hE' k,←hE i,←P.old_eq n i]
      exact (P.P (n+1)).disj (hne i)
    obtain ⟨r,hr,hK,hV⟩:=actual_new_center_disk_neighborhood (disk E)
      (fun i=>(isCompact_closedBall (0:ℂ) 1).image (E i).continuous) (E' k) hDis
    refine ⟨E' k,r,zero_lt_one.trans hr,?_,hV⟩
    change (P.P (n+1)).E k⊆E' k ''ball 0 r
    rw [hE' k];exact hK

include hE hE' in
theorem actual_old_marked_end_input(j:Fin (Q.P n).n)(w:J→ℂ)
    (hw:Near w ((Q.P n).E j)):
    ∃S:EndInput (lev G L n) (lev G L (n+1)) E w (M.k n) (M.k (n+1)) (oldLabel M n j),
      S.K=(Q.P n).E j∧S.D'=(P.P (n+1)).E (fineLabel M n j):=by
  obtain ⟨U,hU,hKU,hUX⟩:=actual_old_end_neighborhood Q n j
  have hAvoid:Disjoint ((Q.P n).E j) (lev G L n):=
    disjoint_left.2 fun z hz he=>he ((Q.P n).sub j hz)
  have hOld:=M.endB n j
  have hFine:=M.endB (n+1) (Q.old n j)
  have hOld':GeneralMultibrot.ActualPrimitiveMarkedCollapse.EndTo ((Q.P n).E j)
      (disk E (oldLabel M n j)) (M.k n):=by
    change GeneralMultibrot.ActualPrimitiveMarkedCollapse.EndTo ((Q.P n).E j)
      (disk E ((M.e n).symm j)) (M.k n)
    rw [←hE];exact hOld
  have hFine':GeneralMultibrot.ActualPrimitiveMarkedCollapse.EndTo ((Q.P n).E j)
      ((P.P (n+1)).E (fineLabel M n j)) (M.k (n+1)):=by
    change GeneralMultibrot.ActualPrimitiveMarkedCollapse.EndTo ((Q.P n).E j)
      ((P.P (n+1)).E ((M.e (n+1)).symm (Q.old n j))) (M.k (n+1))
    rw [←Q.old_eq n j];exact hFine
  refine ⟨⟨(Q.P n).E j,U,(P.P (n+1)).E (fineLabel M n j),
    (Q.P n).compact j,(Q.P n).connected j,(Q.P n).full j,(Q.P n).nontriv j,
    hU,hKU,hUX,hAvoid,hw,hOld',hFine',actual_fine_case M n E E' hE hE' j⟩,rfl,rfl⟩
end GeneralMultibrot.ActualPrimitiveMarkedTowerEndInput
#print axioms GeneralMultibrot.ActualPrimitiveMarkedTowerEndInput.actual_old_marked_end_input
