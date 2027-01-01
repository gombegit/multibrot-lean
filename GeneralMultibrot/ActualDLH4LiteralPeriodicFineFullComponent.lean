/- The literal selected fine palette hole is the ENTIRE physical
inverse component of the actual original base flower, not only
a connected intersection with the enlarged selected cap.
This permits the original native long-window theorem on
exactly the measured physical Ephys. Source only. -/
module
public import GeneralMultibrot.ActualDLRelativeSelectedEarlier
public import GeneralMultibrot.ActualDLDoubleSewnRefinedCap
public import GeneralMultibrot.ActualDLH4PeriodicFineWholeHost
@[expose] public section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualDLDoubleSewnEmbedding
noncomputable section
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3500000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
local notation "p" => towerPeriod 1 T'.relative (i+1)
local notation "n" => towerPeriod base T.q (j+1)

theorem actual_H4_literal_fine_full_component (t:ℕ)(D:RelativeFineTimeData A M t)
    (k:Fin p)(l:Fin D.P.m)(hIdx:D.P.index l=k)
    {z:ℂ}(hz:z∈D.P.D l):
    D.P.D l=connectedComponentIn
      (((criticalIter d c)^[n*t])⁻¹'actualFlower M.packet.Child.L (M.packet.r k)) z:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n*t]
  let B:=actualFlower M.packet.Child.L (M.packet.r k)
  let W:=connectedComponentIn (F⁻¹'B) z
  have hMap:MapsTo F (D.P.D l) B:=by
    simpa only [hIdx] using D.P.maps l
  have hDW:D.P.D l⊆W:=(D.P.conn l).subset_connectedComponentIn hz hMap
  have hBK:B⊆G.K 0:=M.marked.coarseSub k
  have hCap:G.K t=connectedComponentIn (F⁻¹'G.K 0) 0:=by
    rw [G.baseCap,G.K_eq]
  have hzC:z∈G.K t:=D.P.sub l hz
  have hRe:G.K t=connectedComponentIn (F⁻¹'G.K 0) z:=
    hCap.trans (connectedComponentIn_eq (hCap ▸ hzC))
  have hWC:W⊆G.K t:=hRe.symm ▸ connectedComponentIn_mono z (preimage_mono hBK)
  have hWU:W⊆⋃l,D.P.D l:=by
    rw [D.P.physicalUnion]
    intro w hw
    exact ⟨hWC hw,mem_iUnion.2 ⟨k,connectedComponentIn_subset (F⁻¹'B) z hw⟩⟩
  have hWD:W⊆D.P.D l:=actual_finite_closed_partition_member D.P.compact D.P.disjoint
    isPreconnected_connectedComponentIn hWU (show (W∩D.P.D l).Nonempty from ⟨z,hDW hz,hz⟩)
  exact subset_antisymm hDW hWD

end GeneralMultibrot.ActualALMeasuredSelection
