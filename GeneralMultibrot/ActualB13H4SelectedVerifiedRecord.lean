/-  ONE actual selected H4 record producer.
From the literal chosen original fixed-lag record, choose the
actual short and long native packets once, shared Fat and old
star reference, exact source inclusion lifts, and original
retained raw middles. The common real old reference mark is
proved using the same physical old target attachment.
The two-depth native decision precedes positive split. Only the
designated depth is then materialized into the same Pal and
its genuine completed physical prior registry. Finally return
the uniformly bounded VerifiedRecordData on the original
selected rectangle. No independent H4 geometry or width premise. -/
module
public import GeneralMultibrot.ActualB13H4SelectedNativeDecision
public import GeneralMultibrot.ActualB13H4SelectedShortRecordFromNative
public import GeneralMultibrot.ActualB13H4SelectedLongRecordFromNative
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLUniformPhysicalRegistrySize GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALRetainedTransverseMass GeneralMultibrot.ActualDLVerifiedRecordGain
open GeneralMultibrot.ActualDLLaggedPhysicalRecord GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option autoImplicit false
set_option maxHeartbeats 15000000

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
local notation "MR" => GeneralMultibrot.CanonicalIdeal.FullMarkedFlower.M (Sel.selection.Mrect k)
local notation "W" => max (actualShiftedModelWidth M (j+i)+actualShiftedModelWidth M j) (actualShiftedModelWidth M (j+i+2))
variable [NeZero (towerPeriod 1 Sel.T'.relative (i+1))]

theorem actual_H4_selected_verified_record
    (hED:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)(hb:∀n,T.q n≤b)
    (hδ:0<δ)(hδ':δ<1/8):
    Nonempty (VerifiedRecordData ((R).D.X k) W (2*δ) (registryMax d b)
      (degreeMax d b) (dyadicMax d b) (3*(degreeMax d b:ℝ))):=by
  classical
  obtain ⟨Prep⟩:=actual_H4_selected_prepared Sel hED hc hb hδ hδ'
  obtain ⟨Dec⟩:=actual_H4_selected_native_decision Sel Prep hc hδ hδ'
  obtain ⟨_,hX,_,_,_⟩:=actual_selected_record_original_rectangle Sel hδ hδ'
  rw[hX]
  rcases Dec.branch with hLong|hShortP|hShortN
  · exact actual_H4_selected_long_record_from_native Sel Prep.F Prep.Droot (R).selected.s (R).selected.h₁ (R).selected.second Prep.Gap₁
      Prep.L₁ Prep.St₁ Prep.Both.Pair₁ Prep.Both.Q Prep.Both.Target₁ Prep.Both.Ready₁ Dec.N₁
      hED hc hb hδ hδ' Prep.longDiv Prep.longLower Prep.longUpper
      Dec.Raw₁.RetL Dec.Raw₁.hRet Dec.Raw₁.mass Dec.Raw₁.Mid Dec.Raw₁.exactMiddle Dec.U Dec.X₁ Dec.H₁
      (fun x=>(Dec.longLabel x).1) (fun x=>(Dec.longLabel x).2.1) (fun x=>(Dec.longLabel x).2.2.symm) (fun x=>(hLong x).2)
  · exact actual_H4_selected_short_record_from_native Sel Prep.F Prep.Droot Prep.h₀ Prep.T₀ Prep.Gap₀
      Prep.L₀ Prep.St₀ Prep.Both.Pair₀ Prep.Both.Q Prep.Both.Target₀ Prep.Both.Ready₀ Dec.N₀
      hED hc hb hδ hδ' Dec.Raw₀.RetL Dec.Raw₀.hRet Dec.Raw₀.mass Dec.Raw₀.Mid Dec.Raw₀.exactMiddle Dec.u Dec.X₀ Dec.H₀
      (fun x=>(Dec.shortLabel x).1) (fun x=>(Dec.shortLabel x).2.1) (fun x=>(Dec.shortLabel x).2.2.symm) (fun x=>Or.inl (hShortP x))
  · exact actual_H4_selected_short_record_from_native Sel Prep.F Prep.Droot Prep.h₀ Prep.T₀ Prep.Gap₀
      Prep.L₀ Prep.St₀ Prep.Both.Pair₀ Prep.Both.Q Prep.Both.Target₀ Prep.Both.Ready₀ Dec.N₀
      hED hc hb hδ hδ' Dec.Raw₀.RetL Dec.Raw₀.hRet Dec.Raw₀.mass Dec.Raw₀.Mid Dec.Raw₀.exactMiddle Dec.u Dec.X₀ Dec.H₀
      (fun x=>(Dec.shortLabel x).1) (fun x=>(Dec.shortLabel x).2.1) (fun x=>(Dec.shortLabel x).2.2.symm) (fun x=>Or.inr (hShortN x))

end GeneralMultibrot.ActualNormalizedFilledEnd
