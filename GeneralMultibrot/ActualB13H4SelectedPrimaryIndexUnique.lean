/- A low fine hole from the exact earlier native cap and the
primary low fine hole of the same selected gap are literally
the same index: both contain the same nonempty physical coarse
flower and the actual fine palette is pairwise disjoint.
This lets the canonical fine arc use its true Ephys and filter. -/
module
public import GeneralMultibrot.ActualB13H4SelectedNativeFineEnd
public import GeneralMultibrot.ActualB13SelectedRecordPrimaryFineGap
public import GeneralMultibrot.ParameterRaysCore
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_selected_H4_fine_index_unique
    {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
    (t:ℕ)(D:RelativeFineTimeData Sel.A Sel.Rel t)
    (k:Fin (towerPeriod 1 Sel.T'.relative (i+1)))
    (l l':Fin D.P.m)
    (hBase:relativeCoarsePhysical Sel.A Sel.Rel k⊆D.P.D l)
    (hBase':relativeCoarsePhysical Sel.A Sel.Rel k⊆D.P.D l'):
    l=l':=by
  by_contra hne
  obtain ⟨z,hz⟩:=(Sel.Rel.marked.coarse.nontrivial k).nonempty
  exact disjoint_left.1 (D.P.disjoint hne) (hBase hz) (hBase' hz)

end GeneralMultibrot.ActualNormalizedFilledEnd
