/- Exact full global fine inverse component of each selected
model palette member. This is essential for marked regular ray
geometry: model components are not merely subsets of unknown
physical components. Reconstructed proof source, unchecked. -/
module
public import GeneralMultibrot.ActualALRelativeLagFineTime
public import GeneralMultibrot.ActualDLReducedFiberExact

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PolynomialCovering
noncomputable section
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2000000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')

/-- Every selected fine physical component is the entire connected
component of the original polynomial preimage, with its actual
marked center corresponding to the same model component center. -/
theorem actual_AL_relative_fine_full_component (t:ℕ)
    (P:FineTimePalette (a:=A.support.a) hd A.time A.support.J
      (fun k=>actualFlower M.packet.Child.L (M.packet.r k)) t t)(l:Fin P.m):
    let z:=A.support.J.symm (P.z l)
    let F:=((criticalIter d c)^[towerPeriod base T.q (j+1)*t])
    z∈P.D l∧
    F z∈actualFlower M.packet.Child.L (M.packet.r (P.index l))∧
    P.D l=connectedComponentIn (F⁻¹'actualFlower M.packet.Child.L (M.packet.r (P.index l))) z:=by
  intro z F
  let J:=A.support.J
  let g:=criticalIter d A.support.a
  let K:=actualFlower M.packet.Child.L (M.packet.r (P.index l))
  let D:=P.D l
  have hzL:P.z l∈P.L l:=by
    rw [(P.modelComp l).2]
    exact mem_connectedComponentIn (P.modelComp l).1
  have hzD:z∈D:=by
    obtain ⟨w,hw,he⟩:=(P.image l).symm ▸ hzL
    have he':w=z:=by
      change w=J.symm (P.z l)
      rw [←he,J.symm_apply_apply]
    exact he' ▸ hw
  have hzK:F z∈K:=P.maps l hzD
  refine ⟨hzD,hzK,?_⟩
  have hSub:D⊆F⁻¹'K:=fun w hw=>P.maps l hw
  let B:=connectedComponentIn (F⁻¹'K) z
  have hDsub:D⊆B:=(P.conn l).subset_connectedComponentIn hzD hSub
  have hK:K⊆G.K 0:=M.marked.coarseSub _
  have hBK:B⊆G.K t:=by
    have h0:z∈G.K t:=P.sub l hzD
    have hWhole:G.K t=connectedComponentIn (F⁻¹' G.K 0) 0:=by
      rw [G.K_eq,G.baseCap]
    have hBig:connectedComponentIn (F⁻¹' G.K 0) z=G.K t:=by
      rw [hWhole]
      exact (connectedComponentIn_eq (hWhole ▸ h0)).symm
    rw [←hBig]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hzK) ((connectedComponentIn_subset _ _).trans (preimage_mono hK))
  obtain ⟨_,_,hConj⟩:=A.normalized_iterate
  have hBJ:J '' B⊆(g^[t])⁻¹'(J '' K):=by
    rintro _ ⟨w,hw,rfl⟩
    change (g^[t]) (J w)∈J '' K
    rw [←hConj t t w (hBK hw)]
    exact mem_image_of_mem _ (show w ∈ F ⁻¹' K from connectedComponentIn_subset _ _ hw)
  have hJconn:IsPreconnected (J '' B):=isPreconnected_connectedComponentIn.image _ J.continuous.continuousOn
  have hJz:P.z l∈J '' B:=⟨z,mem_connectedComponentIn hzK,J.apply_symm_apply _⟩
  have hJsub:J '' B⊆P.L l:=by
    rw [(P.modelComp l).2]
    exact hJconn.subset_connectedComponentIn hJz hBJ
  refine hDsub.antisymm ?_
  intro w hw
  obtain ⟨v,hv,he⟩:=(P.image l).symm ▸ hJsub (mem_image_of_mem _ hw)
  exact J.injective he ▸ hv

end GeneralMultibrot.ActualALMeasuredSelection
