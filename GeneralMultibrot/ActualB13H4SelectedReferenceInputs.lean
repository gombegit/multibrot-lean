/-  No new geometric or mass assumptions for the actual common
fine reference: the selected TL is nonempty by its genuine mass
bound, and the lag embedding is the existing actual local model
Green disk construction. -/
module
public import GeneralMultibrot.ActualB13H4ActualCommonFineArcFromSelectedReference
public import GeneralMultibrot.ActualNarrowGateDigit
public import GeneralMultibrot.ParameterRaysCore
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory unitInterval
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.ActualNarrowGateDigit
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

variable {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
local notation "R" => Sel.selection
local notation "p" => towerPeriod 1 Sel.T'.relative (i+1)
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k

theorem actual_H4_selected_reference_inputs (hδ:0<δ)(hδ':δ<1)(t:ℕ):
    letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
    (TL).Nonempty∧Nonempty (LagEmbeddedDisk Sel.A t):=by
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  have hW:0<(R).D.X k:=(div_pos (by norm_num:0<(6:ℝ)) hδ).trans_le (R).selected.big
  have hMass:0<ENNReal.ofReal ((1-δ)*(R).D.X k):=
    ENNReal.ofReal_pos.2 (mul_pos (sub_pos.mpr hδ') hW)
  refine ⟨?_,actual_AL_lag_embedded_disk Sel.A (green_sublevel_bounded hd c 1) t⟩
  by_contra h
  have he:TL=∅:=Set.not_nonempty_iff_eq_empty.mp h
  have hm:=(R).selected.transverseMass
  rw[he,measure_empty] at hm
  exact (not_lt_of_ge hm) hMass

end GeneralMultibrot.ActualNormalizedFilledEnd
