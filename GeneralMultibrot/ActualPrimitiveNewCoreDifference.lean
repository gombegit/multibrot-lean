/- Source-only: exact new core union is the actual set difference
between two center level compact unions. Relabeling the marked
new indices does not change the physical difference. -/
module
public import GeneralMultibrot.ActualPrimitiveFilledConcGeometry
public import GeneralMultibrot.ActualPrimitiveFiniteLevelDetour
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry
open GeneralMultibrot.ActualPrimitiveOldLevelRetention
namespace GeneralMultibrot.ActualPrimitiveNewCoreDifference
variable {F:ℂ→ℂ}{K:Set ℂ}(P:PartTower F K)
variable (n m:ℕ)(E:Fin (P.P n).n→ℂ≃ₜℂ)(E':Fin (P.P (n+m)).n→ℂ≃ₜℂ)
variable (hE:∀i,(P.P n).E i=disk E i)(hE':∀i,(P.P (n+m)).E i=disk E' i)
include hE hE' in
theorem actual_old_core_eq_older:
    oldCore E' (range (olderAt P n m))=fineCore E:=by
  have hEq:∀i,disk E' (olderAt P n m i)=disk E i:=by
    intro i;rw[←hE',olderAt_eq,hE]
  ext z;constructor
  · intro hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    obtain ⟨i,he⟩:=j.property
    exact mem_iUnion.2 ⟨i,hEq i ▸ (he.symm ▸ hj)⟩
  · intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨⟨olderAt P n m i,mem_range_self i⟩,(hEq i).symm ▸ hi⟩
include hE hE' in
theorem actual_new_core_eq_difference:
    newCore E' (range (olderAt P n m))=(fineCore E')\(fineCore E):=by
  have hEq:∀i,disk E' (olderAt P n m i)=disk E i:=by
    intro i;rw[←hE',olderAt_eq,hE]
  ext z;constructor
  · intro hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    refine ⟨mem_iUnion.2 ⟨j.val,hj⟩,?_⟩
    intro hOld
    obtain ⟨i,hi⟩:=mem_iUnion.1 hOld
    have hNe:j.val≠olderAt P n m i:=fun he=>j.property ⟨i,he.symm⟩
    apply disjoint_left.1 ((P.P (n+m)).disj hNe)
    · rw[hE'];exact hj
    · rw[hE',hEq];exact hi
  · rintro ⟨hz,hOld⟩
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    have hj':j∉range (olderAt P n m):=by
      rintro ⟨i,rfl⟩
      exact hOld (mem_iUnion.2 ⟨i,hEq i ▸ hj⟩)
    exact mem_iUnion.2 ⟨⟨j,hj'⟩,hj⟩
end GeneralMultibrot.ActualPrimitiveNewCoreDifference
