/- Actual finite marked tower adapters: literal older compact parts
and true coherent Tower.htp supply the exact adjacent ordinary
forward/inverse homotopies and isolated older-end neighborhoods.
No proper-class correspondence is assumed here. -/
module
public import GeneralMultibrot.ActualPrimitiveInverseOrdinaryHomotopy
public import GeneralMultibrot.ActualPrimitiveCoherentMarkTower
@[expose] public section
noncomputable section
open Set Topology Function
open GeneralMultibrot.ActualPrimitiveMarkedRootStage
open GeneralMultibrot.ActualPrimitiveCoherentRootStep hiding extend
open GeneralMultibrot.ActualPrimitiveCoherentMarkTower
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveInverseOrdinaryHomotopy
namespace GeneralMultibrot.ActualPrimitiveAdjacentTowerData
set_option maxHeartbeats 2500000

theorem actual_old_core_sub {F:ℂ→ℂ}{K:Set ℂ}(P:PartTower F K)(n:ℕ):
    core F K n⊆core F K (n+1):=by
  intro z hz
  rw [(P.P n).actual_whole_union] at hz
  obtain ⟨i,hi⟩:=mem_iUnion.mp hz
  have h':z∈(P.P (n+1)).E (P.old n i):=(P.old_eq n i).symm ▸ hi
  exact (P.P (n+1)).sub _ h'

theorem actual_old_level_sub {F:ℂ→ℂ}{K:Set ℂ}(P:PartTower F K)(n:ℕ):
    lev F K (n+1)⊆lev F K n:=compl_subset_compl.mpr (actual_old_core_sub P n)

theorem actual_pre_compl_level(F:ℂ→ℂ)(K:Set ℂ)(n:ℕ):pre F Kᶜ n=lev F K n:=by rw [actual_pre_eq];rfl

theorem actual_old_end_neighborhood {F:ℂ→ℂ}{K:Set ℂ}(P:PartTower F K)(n:ℕ)(i:Fin (P.P n).n):
    ∃U:Set ℂ,IsOpen U∧(P.P n).E i⊆U∧U\(P.P n).E i⊆lev F K (n+1):=by
  let j:=P.old n i
  let B:=⋃k:{k:Fin (P.P (n+1)).n//k≠j},(P.P (n+1)).E k.val
  have hB:IsClosed B:=isClosed_iUnion_of_finite fun k=>((P.P (n+1)).compact k.val).isClosed
  refine ⟨Bᶜ,hB.isOpen_compl,?_,?_⟩
  · intro z hz he
    obtain ⟨k,hk⟩:=mem_iUnion.mp he
    have hz':z∈(P.P (n+1)).E j:=(P.old_eq n i).symm ▸ hz
    exact disjoint_left.mp ((P.P (n+1)).disj k.property) hk hz'
  · intro z hz he
    rw [(P.P (n+1)).actual_whole_union] at he
    obtain ⟨k,hk⟩:=mem_iUnion.mp he
    by_cases hok:k=j
    · apply hz.2
      rw [←P.old_eq n i]
      have hkEq:k=P.old n i:=hok
      rw [←hkEq]
      exact hk
    · exact hz.1 (mem_iUnion.mpr ⟨⟨k,hok⟩,hk⟩)

theorem actual_forward_homotopy_of_tower {d:ℕ}{F G:ℂ→ℂ}{K L:Set ℂ}
    {P:PartTower F K}{Q:PartTower G L}(T:Tower d F G Kᶜ Lᶜ)
    (M:MarkedParts F G K L P Q)
    (hMatch:∀t z,z∈lev F K t→M.h t z=GeneralMultibrot.ActualPrimitiveCoherentRootStep.extend (T.H t) z)
    (n:ℕ):Htp (lev F K (n+1)) (lev G L n) (M.h n) (M.h (n+1)):=by
  obtain ⟨A,hA,h0,h1,hM⟩:=T.htp n
  have hPX:=actual_pre_compl_level F K (n+1)
  have hQY:=actual_pre_compl_level G L n
  refine ⟨A,by simpa only [hPX] using hA,?_,?_,by simpa only [hPX,hQY] using hM⟩
  · intro z hz
    rw [h0 z (hPX.symm ▸ hz),hMatch _ _ (actual_old_level_sub P n hz)]
  · intro z hz
    rw [h1 z (hPX.symm ▸ hz),hMatch _ _ hz]

theorem actual_inverse_homotopy_of_tower {d:ℕ}{F G:ℂ→ℂ}{K L:Set ℂ}
    {P:PartTower F K}{Q:PartTower G L}(T:Tower d F G Kᶜ Lᶜ)
    (M:MarkedParts F G K L P Q)
    (hMatch:∀t z,z∈lev F K t→M.h t z=GeneralMultibrot.ActualPrimitiveCoherentRootStep.extend (T.H t) z)
    (n:ℕ):Htp (lev G L (n+1)) (lev F K n) (M.k n) (M.k (n+1)):=
  actual_inverse_ordinary_homotopy (actual_old_level_sub P n) (actual_old_level_sub Q n)
    (M.H n) (M.H (n+1)) (actual_forward_homotopy_of_tower T M hMatch n)
end GeneralMultibrot.ActualPrimitiveAdjacentTowerData
#print axioms GeneralMultibrot.ActualPrimitiveAdjacentTowerData.actual_inverse_homotopy_of_tower
#print axioms GeneralMultibrot.ActualPrimitiveAdjacentTowerData.actual_old_end_neighborhood
