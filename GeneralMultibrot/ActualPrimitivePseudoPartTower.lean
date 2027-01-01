/- Genuine corrected cyclic-core inverse tower with literal phase labels.
The initial physical cycle is the actual CycleData of the corrected
map; every level is its literal compact preimage partition. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
public import GeneralMultibrot.ActualPrimitivePartTowerExistence
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitivePartTowerExistence
open GeneralMultibrot.ActualPrimitivePseudoCoreParts
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.ActualPrimitivePseudoRegularCover
namespace GeneralMultibrot.ActualPrimitivePseudoPartTower
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem actual_pseudo_cycle_part_tower {d p:ℕ}[NeZero p](hd:2≤d){c:ℂ}{φ:ℂ≃ₜℂ}{A:Set ℂ}
    (T:CycleData d p c φ A)(hφ0:φ 0=0):
    let F:=criticalIter d c∘φ
    let K:=fun i:Fin p=>F^[i.val] '' A
    ∃Q:PartTower F (⋃i,K i),
      ∀i:Fin p,∃! j:Fin (Q.P 0).n,(Q.P 0).E j=K i:=by
  let F:=criticalIter d c∘φ
  let K:=fun i:Fin p=>F^[i.val] '' A
  let P:Parts (⋃i,K i):=
    ⟨p,K,T.compact,T.connected,T.full,T.nontriv,fun i j h=>T.disjoint h,by
      ext z;constructor
      · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact ⟨i.val,i.isLt,hi⟩
      · rintro ⟨i,hi,hz⟩;exact mem_iUnion.2 ⟨⟨i,hi⟩,hz⟩⟩
  have hZ:(0:ℂ)∈K (phase (0:ZMod p)):=by
    change (0:ℂ)∈F^[(phase (0:ZMod p)).val] '' A
    rw[phase_val,ZMod.val_zero,iterate_zero,image_id]
    exact T.zero
  have hIso:=actual_pseudo_phase_isolation φ hd hφ0 K T.compact T.disjoint hZ
    T.map T.criticalComplete T.regularInjective
  obtain ⟨Q⟩:=actual_part_tower (actual_pseudo_proper_for_parts hd c φ)
    (actual_pseudo_open_for_parts hd c φ)
    (fun y=>by simpa only[iterate_one] using
      (actual_pseudo_finite_for_parts (c:=c) (φ:=φ) (by omega:0<d) 1 (finite_singleton y))) P hIso
  refine ⟨Q,fun i=>?_⟩
  exact actual_old_part P (Q.P 0) isOpen_univ (by simp[core]) i
end GeneralMultibrot.ActualPrimitivePseudoPartTower
