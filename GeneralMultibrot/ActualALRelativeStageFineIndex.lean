/- The complete actual time-one relative palette is the literal
finite connected-component partition of the normalized model's
whole fine inverse material. The already chosen Stage's complete
true physical fine holes are the same partition. Recover the
unique index bijection and its actual target coarse-hole identity.
No symbolic cardinal or independently chosen fine enumeration.
Source reconstruction pending fresh verification. -/
module
public import GeneralMultibrot.ActualALLagEmbeddedDisks
public import GeneralMultibrot.ActualALRelativeLagFineTime
public import GeneralMultibrot.ActualALStageRegistry
public import GeneralMultibrot.ActualALStageAvoidanceGeometry

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualALStageFineSetup
open GeneralMultibrot.ActualALStageRegistry GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.CanonicalCoreArea
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3200000

theorem actual_AL_connected_in_closed_partition {α κ:Type*}[TopologicalSpace α][Finite κ]
    (K:κ→Set α)(hc:∀i,IsClosed (K i))(hd:Pairwise (Disjoint on K))
    {C:Set α}(hC:IsPreconnected C)(hSub:C⊆⋃i,K i){i:κ}(hMeet:(C∩K i).Nonempty):
    C⊆K i:=by
  classical
  let R:=⋃j:{j:κ//j≠i},K j
  have hR:IsClosed R:=isClosed_iUnion_of_finite (fun j=>hc j)
  have hCover:C⊆K i∪R:=by
    intro w hw
    obtain ⟨j,hj⟩:=mem_iUnion.mp (hSub hw)
    by_cases he:j=i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j,he⟩,hj⟩)
  intro z hz
  by_contra h
  have hOther:z∈R:=(hCover hz).resolve_left h
  obtain ⟨w,hw,hwi,hwR⟩:=isPreconnected_closed_iff.mp hC (K i) R (hc i) hR hCover hMeet ⟨z,hz,hOther⟩
  obtain ⟨j,hj⟩:=mem_iUnion.mp hwR
  exact disjoint_left.1 (hd j.property.symm) hwi hj

theorem actual_AL_same_finite_connected_partitions {α ι κ:Type*}[TopologicalSpace α][Finite ι][Finite κ]
    (C:ι→Set α)(D:κ→Set α)
    (hc:∀i,IsClosed (C i))(hd:∀j,IsClosed (D j))
    (hC:∀i,IsPreconnected (C i))(hD:∀j,IsPreconnected (D j))
    (hnC:∀i,(C i).Nonempty)(hnD:∀j,(D j).Nonempty)
    (hCd:Pairwise (Disjoint on C))(hDd:Pairwise (Disjoint on D))
    (hEq:(⋃i,C i)=⋃j,D j):
    ∃e:ι≃κ,∀i,C i=D (e i):=by
  classical
  have hEach(i:ι):∃j,C i=D j:=by
    obtain ⟨z,hz⟩:=hnC i
    obtain ⟨j,hj⟩:=mem_iUnion.mp (hEq ▸ mem_iUnion.2 ⟨i,hz⟩)
    have hSub:C i⊆D j:=actual_AL_connected_in_closed_partition D hd hDd (hC i)
      (fun w hw=>hEq ▸ mem_iUnion.2 ⟨i,hw⟩) ⟨z,hz,hj⟩
    have hBack:D j⊆C i:=actual_AL_connected_in_closed_partition C hc hCd (hD j)
      (fun w hw=>hEq.symm ▸ mem_iUnion.2 ⟨j,hw⟩) ⟨z,hj,hz⟩
    exact ⟨j,subset_antisymm hSub hBack⟩
  choose f hf using hEach
  have hBij:Bijective f:=by
    constructor
    · intro i j he
      by_contra hne
      have h:C i=C j:=by rw [hf i,hf j,he]
      obtain ⟨z,hz⟩:=hnC i
      exact disjoint_left.1 (hCd hne) hz (h ▸ hz)
    · intro j
      obtain ⟨z,hz⟩:=hnD j
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hEq.symm ▸ mem_iUnion.2 ⟨j,hz⟩)
      refine ⟨i,?_⟩
      by_contra hne
      exact disjoint_left.1 (hDd hne) (hf i ▸ hi) hz
  exact ⟨Equiv.ofBijective f hBij,hf⟩

theorem actual_AL_stage_fine_union {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}(hH:0<H)
    {L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}
    (St:StageStep hd c H L a i₀):
    (⋃i,fineIslands St i)=(criticalIter d c)⁻¹'(⋃i,actualFlower L i):=by
  refine subset_antisymm ?_ ?_
  · intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    exact mem_iUnion.2 ⟨finePhase St i,St.phaseMaps i hi⟩
  · intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    have hK:criticalIter d c z∈filledJuliaSet d c:=St.oldGlobal i hi
    have hZ:z∈filledJuliaSet d c:=by rwa [←preimage_filledJuliaSet hd c]
    have hU:greenPotential d c z<H/(d:ℝ):=by
      rw [greenPotential_zero_of_mem_filled hd hZ]
      exact div_pos hH (by positivity)
    by_contra he
    have hz':z∈physicalDomain {w|greenPotential d c w<H/(d:ℝ)} (fineIslands St):=⟨hU,he⟩
    exact (St.exactPreimage.le hz').2 hz

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:GeneralMultibrot.ActualFilledEndData.FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}
  (A:PhysicalLagContext G V A₀ N){T':BoundedTower hd E A.support.a b}
  (M:RelativeLagModel A i T')

theorem actual_AL_relative_stage_fine_index
    (U:RelativeFineTimeData A M 1)
    (St:StageStep hd A.support.a (lagModelHeight A) (M.S (i+1)).P.L M.New.y
      (⟨towerPeriod 1 T'.relative (i+1)-1,by have h:=M.pPos;omega⟩:Fin (towerPeriod 1 T'.relative (i+1)))):
    ∃e:Fin (1+d*(towerPeriod 1 T'.relative (i+1)-1))≃Fin U.P.m,
      (∀i,fineIslands St i=U.P.L (e i))∧∀i,finePhase St i=U.P.index (e i):=by
  let P:=U.P
  let J:=A.support.J
  let g:=criticalIter d A.support.a
  have hUnion:(⋃k,fineIslands St k)=⋃l,P.L l:=by
    rw [actual_AL_stage_fine_union (GeneralMultibrot.ActualALMeasuredSelection.lagModelHeight_pos A) St,P.modelUnion,iterate_one]
    congr 1
    exact iUnion_congr (fun k=>(M.packet.Cimg k).symm)
  have hConn(l:Fin P.m):IsPreconnected (P.L l):=P.image l ▸ (P.conn l).image _ J.continuous.continuousOn
  have hClosed(l:Fin P.m):IsClosed (P.L l):=P.image l ▸ ((P.compact l).image J.continuous).isClosed
  have hNt(l:Fin P.m):(P.L l).Nonempty:=P.image l ▸ (P.nontrivial l).nonempty.image J
  have hDis:Pairwise (Disjoint on P.L):=by
    intro l m he
    change Disjoint (P.L l) (P.L m)
    rw [←P.image l,←P.image m]
    exact Set.disjoint_image_of_injective J.injective (P.disjoint he)
  obtain ⟨e,he⟩:=actual_AL_same_finite_connected_partitions (fineIslands St) P.L
    (fun i=>(St.fineCompact i).isClosed) hClosed St.fineConn hConn
    (fun i=>(St.fineNontrivial i).nonempty) hNt St.fineHoles.disj hDis hUnion
  refine ⟨e,he,?_⟩
  intro u
  have hz:P.z (e u)∈P.L (e u):=by rw [(P.modelComp _).2];exact mem_connectedComponentIn (P.modelComp _).1
  have hA:g (P.z (e u))∈actualFlower (M.S (i+1)).P.L (finePhase St u):=St.phaseMaps u ((he u).ge hz)
  have hB:g (P.z (e u))∈actualFlower (M.S (i+1)).P.L (P.index (e u)):=by
    rw [←M.packet.Cimg]
    simpa only [iterate_one] using (P.modelComp (e u)).1
  by_contra h
  exact disjoint_left.1 (St.oldHoles.disj _ _ h) hA hB

end GeneralMultibrot.ActualALMeasuredSelection
