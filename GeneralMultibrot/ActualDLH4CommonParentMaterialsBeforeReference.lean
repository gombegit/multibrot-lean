/- Construct the physical common auxiliary neighborhood BEFORE
selecting either beta half. The two entire original Fat parent
materials lie in the same previous original flower, itself
inside both the physical lag original compact and the chosen
earlier enlarged cap. Therefore all native chosen embeddings
are available on one open neighborhood of BOTH materials. -/
module
public import GeneralMultibrot.ActualDLH4CommonPhysicalReferenceNeighborhood
public import GeneralMultibrot.ActualDLSelectedLagEarlierContext
public import GeneralMultibrot.ActualDLH4BothFatPhasesCommonEarlier
@[expose] public section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.LittleReturnGeometry
noncomputable section
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ActualGRBoundedTowerShift (BoundedTower)
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
open GeneralMultibrot.ActualPhaseAGlobalStarWidths (flowerComplement)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4000000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')

theorem actual_H4_common_parent_materials_before_reference
    (hED:∀c,E.chart c=parameterPhi d hd c)
    (Gp:StageCyclicData T (j+i))(Gn:StageCyclicData T (j+i+1))
    (F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    (k₀ k₁:Fin (towerPeriod base T.q (j+i+2)))
    (r:Fin (towerPeriod base T.q (j+i+1)))
    (hParent:actualFlower Gn.R.L k₀⊆actualFlower Gp.R.L r)
    (hBase:actualFlower Gn.R.L k₀⊆G.K 0)
    (hRoot:(F.C k₀).H.symm F.β=(F.C k₁).H.symm F.β)
    (s:ℕ)(Lt:LagEmbeddedDisk A (s*towerPeriod 1 T'.relative (i+1)))(L₀:LagEmbeddedDisk A 0)
    (Aprev:FilledEnd
      (((criticalIter d c)^[s*T.q (j+i+1)*towerPeriod base T.q (j+i+1)])⁻¹'flowerComplement Gp.R.L 1)
      (connectedComponentIn (((criticalIter d c)^[s*T.q (j+i+1)*towerPeriod base T.q (j+i+1)])⁻¹'
        actualFlower Gp.R.L r) ((criticalIter d c)^[r.val] Gp.y))):
    let P:=(F.C k₀).K∪(F.C k₁).K
    let t:=s*towerPeriod 1 T'.relative (i+1)
    P⊆G.K 0∧
      ∃W:Set ℂ,IsOpen W∧P⊆W∧W⊆Aprev.V∧W⊆(A.time.A t).V∧W⊆(A.time.A 0).V∧
        MapsTo (A.time.A t).H W (Lt.O A)∧MapsTo (A.time.A 0).H W (L₀.O A):=by
  classical
  dsimp only
  let n:=towerPeriod base T.q (j+i+1)
  let u:=T.q (j+i+1)
  let R:=((criticalIter d c)^[s*u*n])
  let B:=connectedComponentIn (R⁻¹'actualFlower Gp.R.L r) ((criticalIter d c)^[r.val] Gp.y)
  have hBase':actualFlower Gn.R.L k₀⊆actualFlower G.R.L G.center:=G.baseCap ▸ hBase
  obtain ⟨z,hz⟩:=(Gn.nontrivial k₀).nonempty
  have hP₀:actualFlower Gp.R.L r⊆actualFlower G.R.L G.center:=
    actual_finite_closed_partition_member G.compact (fun _ _ h=>G.disjoint _ _ h)
      (Gp.conn r) ((subset_iUnion (actualFlower Gp.R.L) r).trans (actual_stage_cyclic_union_nested hED G Gp (by omega)))
      (show (actualFlower Gp.R.L r∩actualFlower G.R.L G.center).Nonempty from
        ⟨z,hParent hz,hBase' hz⟩)
  have hK₀:actualFlower Gp.R.L r⊆G.K 0:=G.baseCap.symm ▸ hP₀
  have hPhase:((finRotate n:Fin n→Fin n)^[s*u*n]) r=r:=
    GeneralMultibrot.ActualPeriodicPhysicalEndTower.actual_full_cycle_iterate_return (finRotate n) (GeneralMultibrot.ActualPhaseAFinePeriodicDegree.actual_finRotate_full_cycle Gp.per.1) (s*u) r
  have hMap:MapsTo R (actualFlower Gp.R.L r) (actualFlower Gp.R.L r):=by
    simpa only [hPhase] using GeneralMultibrot.ActualFineIslandComponentChain.actual_cycle_iterate_maps (finRotate n)
      (actualFlower Gp.R.L) Gp.maps (s*u*n) r
  have hPB:actualFlower Gp.R.L r⊆B:=(Gp.conn r).subset_connectedComponentIn (Gp.anchor r) hMap
  have hSub:littleFill Gn.R.L⊆littleFill Gp.R.L:=by
    rw [Gn.fill,Gp.fill]
    exact actual_arbitrary_base_zero_nested hED T (Nat.le_succ (j+i+1))
  have hn:0<n:=Gp.per.1
  have hu:0<u:=by have:=(T.stage (j+i+1)).S.q_ge;omega
  have hDis:Pairwise (fun i j:Fin n=>Disjoint (actualFlower Gp.R.L i) (actualFlower Gp.R.L j)):=
    fun i j h=>Gp.disjoint i j h
  obtain ⟨hK₀a,hK₀b,_,_⟩:=actual_H4_both_fat_phases_common_earlier hn hu F k₀ k₁ r hSub
    hParent hDis (Gn.nontrivial k₀).nonempty hRoot (A.time.A 0) hK₀
  obtain ⟨hKa,hKb,_,_⟩:=actual_H4_both_fat_phases_common_earlier hn hu F k₀ k₁ r hSub
    hParent hDis (Gn.nontrivial k₀).nonempty hRoot Aprev hPB
  have hUnion:(F.C k₀).K∪(F.C k₁).K⊆G.K 0:=union_subset hK₀a hK₀b
  exact ⟨hUnion,actual_H4_common_physical_reference_neighborhood A _ Lt L₀ Aprev hUnion (union_subset hKa hKb)⟩

end GeneralMultibrot.ActualALMeasuredSelection
