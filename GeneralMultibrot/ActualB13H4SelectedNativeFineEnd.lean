/- The earlier selected literal fine hole, its true original
absolute periodic preimage component and its canonical end
filter are the same compact set. This binds the Ephys/hN of
the long-record constructor and the short native ring to the
same source fine index, not to a separately selected inverse
component or a different normalized end. -/
module
public import GeneralMultibrot.ActualB13SelectedH4SameEarlierPalette
public import GeneralMultibrot.ActualDLH4LiteralPeriodicFineFullComponent
public import GeneralMultibrot.ActualALLagH1SelectedRegistryModelReference
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3100000

theorem actual_selected_H4_native_fine_end
    {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
    (s:ℕ)(D:RelativeFineTimeData Sel.A Sel.Rel (s*towerPeriod 1 Sel.T'.relative (i+1)))
    (k:Fin (towerPeriod 1 Sel.T'.relative (i+1)))(l:Fin D.P.m)
    (hIndex:D.P.index l=k)
    (k':Fin (towerPeriod 1 T.q (j+i+2)))
    (hEq:relativeCoarsePhysical Sel.A Sel.Rel k=actualFlower (X.G (j+i+1)).R.L k')
    (hBase:relativeCoarsePhysical Sel.A Sel.Rel k⊆D.P.D l):
    let t:=s*towerPeriod 1 Sel.T'.relative (i+1)
    let Gn:=X.G (j+i+1)
    let Ephys:=D.P.D l
    let R₀:=Sel.A.time.A t
    Ephys=connectedComponentIn
      (((criticalIter d c)^[towerPeriod 1 T.q (j+i+2)*s])⁻¹'actualFlower Gn.R.L k')
      ((criticalIter d c)^[k'.val] Gn.y)∧
    IsCompact Ephys∧IsPreconnected Ephys∧actualFlower Gn.R.L k'⊆Ephys∧
    physicalF R₀.D (actualSewnFineHole Sel.A Sel.Rel t D) (some l)=𝓝ˢ (R₀.H ''Ephys):=by
  dsimp only
  let Gn:=X.G (j+i+1)
  have hBase':actualFlower Gn.R.L k'⊆D.P.D l:=hEq ▸ hBase
  have hz:((criticalIter d c)^[k'.val] Gn.y)∈D.P.D l:=hBase' (Gn.anchor k')
  have hTime:towerPeriod 1 T.q (j+1)*(s*towerPeriod 1 Sel.T'.relative (i+1))=
      towerPeriod 1 T.q (j+i+2)*s:=by
    rw[actual_DL_relative_absolute_period Sel.A Sel.Rel]
    ring
  have hFull:=actual_H4_literal_fine_full_component Sel.A Sel.Rel
    (s*towerPeriod 1 Sel.T'.relative (i+1)) D k l hIndex hz
  change D.P.D l=connectedComponentIn
    (((criticalIter d c)^[towerPeriod 1 T.q (j+1)*(s*towerPeriod 1 Sel.T'.relative (i+1))])⁻¹'
      relativeCoarsePhysical Sel.A Sel.Rel k) _ at hFull
  rw[hTime,hEq] at hFull
  exact ⟨hFull,D.P.compact l,D.P.conn l,hBase',rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
