/- The two raw selected native depths, one actual F, one common
physical old target section and independent exact stage Aprev/Pal
choices. Keep all actual descendants together across the raw
decision and later extraction; no re-selection after measuring. -/
module
public import GeneralMultibrot.ActualB13H4LagReady
public import GeneralMultibrot.ActualB13H4LagFatPairFromExactStage
public import GeneralMultibrot.ActualDynamicalBoettcher
public import GeneralMultibrot.ParameterRaysCore
public import GeneralMultibrot.RepellingLandingMotion
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALPhysicalCornerMass
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualALWideSheetAtlas
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualDLContextFatBundle GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5600000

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

variable [NeZero (towerPeriod 1 Sel.T'.relative (i+1))]
local notation "b₀" => Sel.selection.a k
local notation "Q₀" => Sel.Rel.marked.B.S.P
local notation "k₀" => Sel.Rel.marked.B.S.h
local notation "B" => Sel.A.time.A 0
local notation "near" => Sel.selection.selected.Ref.ref.Dmod.arc.e
local notation "far" => Sel.selection.selected.Ref.ref.Dmod.arc.f
local notation "Ω" => Sel.selection.H1.J.D₀.emb ''(Sel.A.support.J.symm ''actualStarDisk (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (Sel.Rel.Z i)) Sel.selection.H1.C Sel.selection.x)
local notation "w" => Sel.selection.H1.J.D₀.emb (Sel.A.support.J.symm Sel.selection.x.val)
local notation "O₀" => Sel.selection.H1.J.D₀.emb ''(Sel.A.support.J.symm ''cell d hd Sel.A.support.a (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.X (Sel.Rel.Z i))
  (lagModelHeight Sel.A) (GeneralMultibrot.ActualPhaseANestedRefinement.CellSystem.sample (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (Sel.Rel.Z i)) near))
local notation "O₁" => Sel.selection.H1.J.D₀.emb ''(Sel.A.support.J.symm ''cell d hd Sel.A.support.a (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.X (Sel.Rel.Z i))
  (lagModelHeight Sel.A) (GeneralMultibrot.ActualPhaseANestedRefinement.CellSystem.sample (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (Sel.Rel.Z i)) far))
local notation "K₀" => GeneralMultibrot.ActualFilledEndData.FilledEnd.H B ''relativeCoarsePhysical Sel.A Sel.Rel near
local notation "K₁" => GeneralMultibrot.ActualFilledEndData.FilledEnd.H B ''relativeCoarsePhysical Sel.A Sel.Rel far

variable (F:OriginalFatStagePacket (hd:=hd) (X.G (j+i)).R (X.G (j+i+1)).R)
variable (Droot:ActualH4FatRootData Sel F)
variable (s:ℕ)(ht:s*(towerPeriod 1 Sel.T'.relative (i+1))≤(Par.S*(towerPeriod 1 Sel.T'.relative (i+1))))
    (Tst:ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x s)
    (Gap:∀x:(transverse Sel.selection.selected.Ret Sel.selection.selected.k),ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x Tst
        ⟨((Sel.selection.selected.k),x.val),((Sel.selection).selected.sub x.property).1.1⟩)
variable (L:ActualH4LagSpecific Sel s ht Tst Gap)
variable (s₁:ℕ)(ht₁:s₁*(towerPeriod 1 Sel.T'.relative (i+1))≤(Par.S*(towerPeriod 1 Sel.T'.relative (i+1))))
    (Tst₁:ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s₁*(towerPeriod 1 Sel.T'.relative (i+1))) ht₁ (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x s₁)
    (Gap₁:∀x:(transverse Sel.selection.selected.Ret Sel.selection.selected.k),ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s₁*(towerPeriod 1 Sel.T'.relative (i+1))) ht₁ (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x Tst₁
        ⟨((Sel.selection.selected.k),x.val),((Sel.selection).selected.sub x.property).1.1⟩)
variable (L₁:ActualH4LagSpecific Sel s₁ ht₁ Tst₁ Gap₁)

variable (St:ActualH4NativeStageExact Sel s ht Tst Gap L)
variable (St₁:ActualH4NativeStageExact Sel s₁ ht₁ Tst₁ Gap₁ L₁)

structure ActualH4TwoNativeReady where
  Pair₀:ActualH4LagFatPair Sel s ht Tst Gap L F Droot
  Pair₁:ActualH4LagFatPair Sel s₁ ht₁ Tst₁ Gap₁ L₁ F Droot
  materialNear₀:Pair₀.near.mat⊆St.Aprev.V
  materialFar₀:Pair₀.far.mat⊆St.Aprev.V
  materialNear₁:Pair₁.near.mat⊆St₁.Aprev.V
  materialFar₁:Pair₁.far.mat⊆St₁.Aprev.V
  Q:ActualH4TargetCommon Sel
  Target₀:ActualH4LagTarget Sel F Droot s ht Tst Gap L Pair₀ Q
  Target₁:ActualH4LagTarget Sel F Droot s₁ ht₁ Tst₁ Gap₁ L₁ Pair₁ Q
  Ready₀:ActualH4LagReady Sel F Droot s ht Tst Gap L Pair₀ Q Target₀
  Ready₁:ActualH4LagReady Sel F Droot s₁ ht₁ Tst₁ Gap₁ L₁ Pair₁ Q Target₁

theorem actual_H4_two_native_ready
    (hED:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)
    (hs:0<s)(hs₁:0<s₁)(hNon:(TL).Nonempty):
    Nonempty (ActualH4TwoNativeReady Sel F Droot s ht Tst Gap L s₁ ht₁ Tst₁ Gap₁ L₁ St St₁):=by
  classical
  obtain ⟨P₀,hN₀,hF₀⟩:=actual_H4_lag_fat_pair_from_exact_chosen_Aprev Sel F Droot s ht Tst Gap L St
    hED hc hs hNon
  obtain ⟨P₁,hN₁,hF₁⟩:=actual_H4_lag_fat_pair_from_exact_chosen_Aprev Sel F Droot s₁ ht₁ Tst₁ Gap₁ L₁ St₁
    hED hc hs₁ hNon
  obtain ⟨Q,⟨T₀⟩,⟨T₁⟩⟩:=actual_H4_shared_target_for_literal_pairs Sel F Droot
    s ht Tst Gap L P₀ s₁ ht₁ Tst₁ Gap₁ L₁ P₁
  obtain ⟨R₀⟩:=actual_H4_lag_ready_from_shared_section Sel F Droot s ht Tst Gap L P₀ Q T₀
  obtain ⟨R₁⟩:=actual_H4_lag_ready_from_shared_section Sel F Droot s₁ ht₁ Tst₁ Gap₁ L₁ P₁ Q T₁
  exact ⟨⟨P₀,P₁,hN₀,hF₀,hN₁,hF₁,Q,T₀,T₁,R₀,R₁⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
