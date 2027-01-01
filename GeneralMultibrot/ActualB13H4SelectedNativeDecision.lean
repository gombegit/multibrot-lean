/- Direct exact actual two-depth decision on original measured
leaf sets. Both stage-specific earlier native references and raw
middles are retained; the common canonical old mark is proved
independently once, not assumed identical merely modulo one. -/
module
public import GeneralMultibrot.ActualB13H4SelectedCommonLowerMark
public import GeneralMultibrot.ActualB13H4NativeReferenceOnExactStage
public import GeneralMultibrot.ActualB13H4SelectedRawRetainedMiddle
public import GeneralMultibrot.ActualDLH4LiteralTwoDepthChosenDecision
public import GeneralMultibrot.ParameterRaysCore
public import GeneralMultibrot.RepellingLandingMotion
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval MeasureTheory
open scoped ENNReal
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
open GeneralMultibrot.ActualDLLaggedPhysicalRecord GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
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



local notation "MR" => GeneralMultibrot.CanonicalIdeal.FullMarkedFlower.M (Sel.selection.Mrect k)
variable (s:ℕ)(ht:s*(towerPeriod 1 Sel.T'.relative (i+1))≤(Par.S*(towerPeriod 1 Sel.T'.relative (i+1))))(Tst:ActualH4SelectedTest Sel s ht)
    (Gap:∀x:(transverse Sel.selection.selected.Ret Sel.selection.selected.k),ActualH4SelectedGap Sel s ht Tst x)
    (L:ActualH4LagSpecific Sel s ht Tst Gap)
structure ActualH4RawRetained where
  RetL:Set ℝ
  hRet:RetL⊆TL
  mass:ENNReal.ofReal ((1-2*δ)*((MR).R.W-2))≤volume RetL
  Mid:∀x:RetL,LiteralLaggedMiddle
      (N:=physicalF (Sel.A.time.A (s*p)).D (actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S))
      (YS:=actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S)
      (v:=fun r:ℝ=>actualH4RawSelectedV Sel s ht ⟨x.val,hRet x.property⟩
        (Set.projIcc 0 1 zero_le_one r))
      L.Cnear MR ((Gap ⟨x.val,hRet x.property⟩).st.1:ℝ)
  exactMiddle:∀x:RetL,(Mid x).β=L.α ⟨x.val,hRet x.property⟩∧
      (Mid x).t=((Gap ⟨x.val,hRet x.property⟩).st.2:ℝ)

theorem actual_H4_raw_retained_exists (hδ:0<δ)(hδ':δ<1/8):
    Nonempty (ActualH4RawRetained Sel s ht Tst Gap L):=by
  obtain ⟨Ret,hRet,hMass,Mid,hEq⟩:=actual_H4_selected_raw_retained_middle Sel s ht Tst Gap L hδ hδ'
  exact ⟨⟨Ret,hRet,hMass,Mid,hEq⟩⟩

variable (Prep:ActualH4SelectedPrepared Sel)
local notation "T₀" => Prep.T₀
local notation "T₁" => Sel.selection.selected.second
local notation "L₀" => Prep.L₀
local notation "L₁" => Prep.L₁
local notation "St₀" => Prep.St₀
local notation "St₁" => Prep.St₁
local notation "Bprep" => Prep.Both

abbrev ActualH4Native₀ :=
  ActualH4NativeReferenceExact Sel Prep.F Prep.Droot 1 Prep.h₀ T₀ Prep.Gap₀ L₀ St₀ (Bprep).Pair₀ (Bprep).Q (Bprep).Target₀ (Bprep).Ready₀
abbrev ActualH4Native₁ :=
  ActualH4NativeReferenceExact Sel Prep.F Prep.Droot (R).selected.s (R).selected.h₁ T₁ Prep.Gap₁ L₁ St₁ (Bprep).Pair₁ (Bprep).Q (Bprep).Target₁ (Bprep).Ready₁
abbrev ActualH4Raw₀ := ActualH4RawRetained Sel 1 Prep.h₀ T₀ Prep.Gap₀ L₀
abbrev ActualH4Raw₁ := ActualH4RawRetained Sel (R).selected.s (R).selected.h₁ T₁ Prep.Gap₁ L₁

structure ActualH4SelectedNativeDecision where
  N₀:ActualH4Native₀ Sel Prep
  N₁:ActualH4Native₁ Sel Prep
  Raw₀:ActualH4Raw₀ Sel Prep
  Raw₁:ActualH4Raw₁ Sel Prep
  oldMarkEq:((Bprep).Target₀.ζ.path 0).re=((Bprep).Target₁.ζ.path 0).re
  u:Raw₀.RetL→ℝ
  U:Raw₁.RetL→ℝ
  X₀:Raw₀.RetL→ℝ
  X₁:Raw₁.RetL→ℝ
  H₀:Raw₀.RetL→ℝ
  H₁:Raw₁.RetL→ℝ
  shortLabel:∀x:Raw₀.RetL,(MR).lower (u x)=x.val+1∧N₀.Es.k (X₀ x)=N₀.Eg.k (u x)∧
    N₀.Ep.k ((Raw₀.Mid x).β.path 0).re=N₀.Et.k (H₀ x)
  longLabel:∀x:Raw₁.RetL,(MR).lower (U x)=x.val+1∧N₁.Es.k (X₁ x)=N₁.Eg.k (U x)∧
    N₁.Ep.k ((Raw₁.Mid x).β.path 0).re=N₁.Et.k (H₁ x)
  branch:(∀x:Raw₁.RetL,|X₁ x-N₁.xRef|≤18∧|(St₁).retNative.ν (H₁ x)-(St₁).retNative.ν N₁.ηRef|≤18)∨
    (∀x:Raw₀.RetL,17<X₀ x-N₀.xRef∧(St₀).retNative.ν (H₀ x)-(St₀).retNative.ν N₀.ηRef≤X₀ x-N₀.xRef+1)∨
    (∀x:Raw₀.RetL,X₀ x-N₀.xRef< -17∧X₀ x-N₀.xRef-1≤(St₀).retNative.ν (H₀ x)-(St₀).retNative.ν N₀.ηRef)

theorem actual_H4_selected_native_decision(hc:c∈RepellingInfinite d)(hδ:0<δ)(hδ':δ<1/8):
    Nonempty (ActualH4SelectedNativeDecision Sel Prep):=by
  classical
  have hPos:0<(R).selected.s:=by have:=Prep.longLower;omega
  obtain ⟨N₀⟩:=actual_H4_native_reference_on_exact_stage Sel Prep.F Prep.Droot 1 Prep.h₀ T₀ Prep.Gap₀ L₀ St₀
    (Bprep).Pair₀ (Bprep).Q (Bprep).Target₀ (Bprep).Ready₀ hc one_pos (Bprep).materialNear₀
  obtain ⟨N₁⟩:=actual_H4_native_reference_on_exact_stage Sel Prep.F Prep.Droot (R).selected.s (R).selected.h₁ T₁ Prep.Gap₁ L₁ St₁
    (Bprep).Pair₁ (Bprep).Q (Bprep).Target₁ (Bprep).Ready₁ hc hPos (Bprep).materialNear₁
  obtain ⟨Raw₀⟩:=actual_H4_raw_retained_exists Sel 1 Prep.h₀ T₀ Prep.Gap₀ L₀ hδ hδ'
  obtain ⟨Raw₁⟩:=actual_H4_raw_retained_exists Sel (R).selected.s (R).selected.h₁ T₁ Prep.Gap₁ L₁ hδ hδ'
  have hMark:=actual_H4_selected_common_lower_mark Sel Prep hc
  obtain ⟨hW,hX,hBase,hTL,hMass⟩:=actual_selected_record_original_rectangle Sel hδ hδ'
  have hx₀:∀x:Raw₀.RetL,x.val∈Ioo 0 ((MR).R.W-2):=fun x=>hX ▸ hTL (Raw₀.hRet x.property)
  have hx₁:∀x:Raw₁.RetL,x.val∈Ioo 0 ((MR).R.W-2):=fun x=>hX ▸ hTL (Raw₁.hRet x.property)
  obtain ⟨u,U,X₀,X₁,H₀,H₁,hShort,hLong,hBranch⟩:=
    actual_H4_literal_two_depth_native_labels_and_decision
      (N₀:=physicalF (Sel.A.time.A (1*p)).D (actualSewnFineHole Sel.A Sel.Rel (1*p) (T₀).S))
      (N₁:=physicalF (Sel.A.time.A ((R).selected.s*p)).D
        (actualSewnFineHole Sel.A Sel.Rel ((R).selected.s*p) (T₁).S))
      (L₀).Cnear (L₁).Cnear MR hW
      (fun x:Raw₀.RetL=>x.val) (fun x:Raw₁.RetL=>x.val) hx₀ hx₁ Raw₀.Mid Raw₁.Mid
      N₀.Eg.km N₀.Eg.ks N₀.Eg.kp N₀.Es.km N₀.Es.ks N₀.Es.kp
      N₁.Eg.km N₁.Eg.kp N₁.Es.km N₁.Es.ks N₁.Es.kp N₀.Et.ks N₁.Et.ks
      N₀.nativeCompare N₁.nativeCompare N₀.oldRef (by rw[hMark];exact N₁.oldRef)
      N₀.refPin (N₁.refPin.trans hMark.symm) N₀.newRef.symm N₁.newRef.symm
  exact ⟨⟨N₀,N₁,Raw₀,Raw₁,hMark,u,U,X₀,X₁,H₀,H₁,hShort,hLong,hBranch⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
