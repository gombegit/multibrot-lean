/- The actual originally selected retained labels already omit
both exact early depth corner masks. Their two unique cross
gaps come from the original selection before any native rings,
positive-split test, or later measured trimming. -/
module
public import GeneralMultibrot.ActualB13SelectedRecordLiteralPrefix
public import GeneralMultibrot.ActualALActualTwoDepthSelection
public import GeneralMultibrot.ParameterRaysCore
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

variable {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
local notation "R" => Sel.selection
local notation "p" => towerPeriod 1 Sel.T'.relative (i+1)
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k

theorem actual_H4_retained_two_depth_raw_witnesses:
    letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
    (∀x:TL,(k,x.val)∉(R).selected.first.Test.corner)∧
    (∀x:TL,(k,x.val)∉(R).selected.second.Test.corner)∧
    (∀x:TL,Nonempty (ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (R).D (R).Mrect p (R).selected.h₀ (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x (R).selected.first
      ⟨(k,x.val),((R).selected.sub x.property).1.1⟩))∧
    (∀x:TL,Nonempty (ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (R).D (R).Mrect ((R).selected.s*p) (R).selected.h₁ (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x (R).selected.second
      ⟨(k,x.val),((R).selected.sub x.property).1.1⟩)):=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  have hKeep(x:TL):(k,x.val)∈(R).selected.Ret:=x.property
  have hClean(x:TL): (k,x.val)∉
      (actualTimeBad Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp (R).D (R).Mrect (R).initial
        (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x (R).selected.first∪
       actualTimeBad Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp (R).D (R).Mrect (R).initial
        (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x (R).selected.second):=by
    exact ((Set.ext_iff.mp (R).selected.retained (k, x.val)).mp (hKeep x)).2
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    exact hClean x (Or.inl (Or.inl hx))
  · intro x hx
    exact hClean x (Or.inr (Or.inl hx))
  · intro x
    exact (R).selected.firstGap ⟨(k,x.val),hKeep x⟩
  · intro x
    exact (R).selected.secondGap ⟨(k,x.val),hKeep x⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
