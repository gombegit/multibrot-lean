/- S5 arbitrary rotation TIME, not a full-period test.
At time t the true inverse component containing the original
physical flower C_i has target index (finRotate^[t]) i.
The original source compact is retained, not replaced by a
different rotated physical flower. Source-only. -/
module
public import GeneralMultibrot.ActualALLagEmbeddedDisks
public import GeneralMultibrot.ActualALRelativeCoarseAtlas
public import GeneralMultibrot.ActualALRelativeLagFineTime
public import GeneralMultibrot.ActualALRelativePalettePrimary
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2300000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
local notation "p" => towerPeriod 1 T'.relative (i+1)
local notation "g" => criticalIter d A.support.a

theorem actual_AL_arbitrary_time_primary_palette (t:ℕ)(S:RelativeFineTimeData A M t):
    ∀i:Fin p,∃j:Fin S.P.m,S.P.index j=((finRotate p:Fin p→Fin p)^[t]) i∧
      relativeCoarsePhysical A M i⊆S.P.D j:=by
  let Bmodel := actualFlower (M.S (i+1)).P.L
  let F:=g^[t]
  have hGeo:=actual_state_next_flowers hd (T'.bound (i+1)).1 A.support.ha
    (M.Z (i+1)).per (GeneralMultibrot.ActualALMeasuredSelection.lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
    (M.S i).geom (M.S (i+1)).geom (M.Z i).cell M.New M.sub
  have hCov:(⋃j,S.P.L j)=F⁻¹'(⋃i,Bmodel i):=
    S.P.modelUnion.trans (congrArg (fun U:Set ℂ=>F⁻¹'U) (iUnion_congr M.packet.Cimg))
  have hMove:∀i,MapsTo g (Bmodel i) (Bmodel (finRotate p i)):=actual_flower_forward_rotate (M.S (i+1)).P.L
  have hBd:Pairwise (Disjoint on Bmodel):=fun l r hne=>
    ((M.Z i).cell.disjoint hne).mono (hGeo l).2.2.2.2.2.2 (hGeo r).2.2.2.2.2.2
  have hComp(j:Fin S.P.m):S.P.L j=connectedComponentIn (F⁻¹'Bmodel (S.P.index j)) (S.P.z j):=by
    dsimp only [Bmodel]
    rw [←M.packet.Cimg];exact (S.P.modelComp j).2
  intro k
  let k':Fin p:=((finRotate p:Fin p→Fin p)^[t]) k
  have hMap:MapsTo F (Bmodel k) (Bmodel k'):=fun z hz=>GeneralMultibrot.ActualFineIslandComponentChain.actual_cycle_iterate_maps (finRotate p) Bmodel hMove t k hz
  let z:=g^[k.val] M.New.y
  have hz:z∈Bmodel k:=(hGeo k).2.2.1
  have hzU:z∈⋃j,S.P.L j:=hCov.symm ▸ mem_iUnion.2 ⟨k',hMap hz⟩
  obtain ⟨j,hj⟩:=mem_iUnion.1 hzU
  have hIdx:S.P.index j=k':=by
    by_contra hn
    exact disjoint_left.1 (hBd hn) (connectedComponentIn_subset (F⁻¹'Bmodel (S.P.index j)) (S.P.z j) ((hComp j).le hj)) (hMap hz)
  have hB:Bmodel k⊆S.P.L j:=by
    rw [hComp j,connectedComponentIn_eq (hComp j ▸ hj),hIdx]
    exact (hGeo k).2.1.subset_connectedComponentIn hz hMap
  refine ⟨j,hIdx,?_⟩
  intro v hv
  have hJ:A.support.J v∈S.P.L j:=hB ((M.packet.Cimg k).le (mem_image_of_mem _ hv))
  obtain ⟨w,hw,he⟩:=(S.P.image j).symm ▸ hJ
  exact A.support.J.injective he ▸ hw

open scoped Fin.NatCast
include M in
theorem actual_AL_rotation_index_formula (t:ℕ)(k:Fin p):
    (((finRotate p:Fin p→Fin p)^[t]) k).val=(k.val+t)%p:=by
  haveI:NeZero p:=⟨Nat.ne_of_gt (by have := M.pPos; omega)⟩
  have he:∀t:ℕ,∀i:Fin p,((finRotate p:Fin p→Fin p)^[t]) i=i+(t:Fin p):=by
    intro t;induction t with
    | zero=>simp
    | succ t ih=>intro i;rw [iterate_succ_apply',finRotate_apply,ih,Nat.cast_succ,add_assoc]
  rw [he,Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]

end GeneralMultibrot.ActualALMeasuredSelection
