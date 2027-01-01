/- The original phase selected by the earlier-cap packet is
the literal relative packet phase, not merely a compact flower
of the same shape. Exact equality follows from actual nonempty
pairwise disjoint physical flowers. -/
module
public import GeneralMultibrot.ActualB13H4SelectedNativeStagePacket
public import GeneralMultibrot.ParameterRaysCore
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_H4_selected_original_phase_exact
    {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
    (k:Fin (towerPeriod 1 Sel.T'.relative (i+1)))
    (k':Fin (towerPeriod 1 T.q (j+i+2)))
    (hBase:relativeCoarsePhysical Sel.A Sel.Rel k=actualFlower (X.G (j+i+1)).R.L k'):
    k'.val=(Sel.Rel.packet.r k).val:=by
  let Gn:=X.G (j+i+1)
  obtain ⟨k₀,hk₀,hFlower⟩:=actual_DL_relative_selected_stage_flower Sel.A Sel.Rel Gn k
  have hEq:k'=k₀:=by
    by_contra hne
    obtain ⟨z,hz⟩:=(Sel.Rel.marked.coarse.nontrivial k).nonempty
    exact disjoint_left.1 (Gn.disjoint _ _ hne) (hBase ▸ hz) (hFlower ▸ hz)
  exact (congrArg Fin.val hEq).trans hk₀

end GeneralMultibrot.ActualNormalizedFilledEnd
