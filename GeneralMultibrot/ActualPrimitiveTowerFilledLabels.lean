/- Literal older compact union inside the next center partition, and
actual inverse end approach through the same marked homeomorphism. -/
module
public import GeneralMultibrot.ActualPrimitiveDetouredTowerClass
public import GeneralMultibrot.ActualPrimitiveFilledConcGeometry
public import GeneralMultibrot.ActualPrimitiveMappedRawBlock
@[expose] public section
noncomputable section
open Set Function Metric Topology
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass
open GeneralMultibrot.ActualPrimitiveAdjacentEndInput
open GeneralMultibrot.ActualPrimitiveMarkedTowerEndInput
namespace GeneralMultibrot.ActualPrimitiveTowerFilledLabels
set_option maxHeartbeats 2600000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(n:ℕ)
variable (E:Fin (P.P n).n→ℂ≃ₜℂ)(E':Fin (P.P (n+1)).n→ℂ≃ₜℂ)
variable (hE:∀i,(P.P n).E i=disk E i)(hE':∀i,(P.P (n+1)).E i=disk E' i)
include hE hE' in
theorem actual_old_center_core_eq:oldCore E' (range (P.old n))=⋃i,disk E i:=by
  ext z;constructor
  · intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    obtain ⟨j,hj⟩:=i.property
    refine mem_iUnion.mpr ⟨j,?_⟩
    rw [←hE j,←P.old_eq n j,hj,hE'];exact hi
  · intro hz
    obtain ⟨j,hj⟩:=mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨⟨P.old n j,mem_range_self j⟩,?_⟩
    rw [←hE' _,P.old_eq n j,hE];exact hj
include hE' in
theorem actual_old_fine_mark_disk (j:Fin (Q.P n).n):
    disk E' (fineLabel M n j)=(P.P (n+1)).E ((M.e (n+1)).symm (Q.old n j)):=
  (hE' _).symm

theorem actual_inverse_mark_near (β:J→lev G L n)(j:Fin (Q.P n).n)
    (hNear:Near (fun t=>(β t:ℂ)) ((Q.P n).E j)):
    Near (fun t=>(inverseMap M n E hE (β t):ℂ)) (disk E ((M.e n).symm j)):=by
  intro V hV hSub
  obtain ⟨U,hU,hUsub,hMap⟩:=M.endB n j V hV (by rw [hE];exact hSub)
  obtain ⟨δ,hδ,hA⟩:=hNear U hU hUsub
  refine ⟨δ,hδ,fun t ht=>?_⟩
  change (inverseMap M n E hE (β t):ℂ)∈V
  rw [inverseMap_value M n E hE]
  exact hMap ⟨hA t ht,fun hz=>(β t).property ((Q.P n).sub _ hz)⟩
end GeneralMultibrot.ActualPrimitiveTowerFilledLabels
#print axioms GeneralMultibrot.ActualPrimitiveTowerFilledLabels.actual_old_center_core_eq
#print axioms GeneralMultibrot.ActualPrimitiveTowerFilledLabels.actual_inverse_mark_near
