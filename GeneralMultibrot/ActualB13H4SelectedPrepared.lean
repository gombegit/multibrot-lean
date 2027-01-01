/- Exact actual selection to both native earlier Aprev/Pal packets
and the jointly calibrated measured-reference packet. Both unique
gaps are obtained from the ORIGINAL retained set, and the first
physical test is transported only across the literal equality 1*p=p.
One fixed physical Fat packet is used at both selected depths. -/
module
public import GeneralMultibrot.ActualB13H4TwoNativeReady
public import GeneralMultibrot.ActualB13H4RetainedTwoDepthRawWitnesses
public import GeneralMultibrot.ActualDLOriginalFatStagePacket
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


abbrev ActualH4SelectedTest (s:ℕ)(ht:s*p≤l) :=
  ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
    (R).D (R).Mrect (s*p) ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x s

abbrev ActualH4SelectedGap (s:ℕ)(ht:s*p≤l)(Tst:ActualH4SelectedTest Sel s ht)(x:TL) :=
  ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
    (R).D (R).Mrect (s*p) ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x Tst
      ⟨(k,x.val),((R).selected.sub x.property).1.1⟩

/-- The short Tst is not a new test: its heterogeneous equality to
the original selected first test is retained explicitly. -/
structure ActualH4SelectedPrepared where
  h₀:1*p≤l
  T₀:ActualH4SelectedTest Sel 1 h₀
  firstExact:HEq T₀ (R).selected.first
  Gap₀:∀x:TL,ActualH4SelectedGap Sel 1 h₀ T₀ x
  Gap₁:∀x:TL,ActualH4SelectedGap Sel (R).selected.s (R).selected.h₁ (R).selected.second x
  L₀:ActualH4LagSpecific Sel 1 h₀ T₀ Gap₀
  L₁:ActualH4LagSpecific Sel (R).selected.s (R).selected.h₁ (R).selected.second Gap₁
  St₀:ActualH4NativeStageExact Sel 1 h₀ T₀ Gap₀ L₀
  St₁:ActualH4NativeStageExact Sel (R).selected.s (R).selected.h₁ (R).selected.second Gap₁ L₁
  F:OriginalFatStagePacket (hd:=hd) (X.G (j+i)).R (X.G (j+i+1)).R
  Droot:ActualH4FatRootData Sel F
  Both:ActualH4TwoNativeReady Sel F Droot 1 h₀ T₀ Gap₀ L₀ (R).selected.s
    (R).selected.h₁ (R).selected.second Gap₁ L₁ St₀ St₁
  shortPhase:St₀.phase=Droot.near
  longPhase:St₁.phase=Droot.near
  longDiv:T.q (j+i+2)∣(R).selected.s
  longLower:3*T.q (j+i+2)+10≤(R).selected.s
  longUpper:(R).selected.s<4*T.q (j+i+2)+10
  longMax:4*T.q (j+i+2)+10≤10*b

theorem actual_H4_selected_prepared
    (hED:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)
    (hb:∀n,T.q n≤b)(hδ:0<δ)(hδ':δ<1/8):
    Nonempty (ActualH4SelectedPrepared Sel):=by
  classical
  have hδ1:δ<1:=by linarith
  obtain ⟨hn₀,hn₁,hg₀,hg₁⟩:=actual_H4_retained_two_depth_raw_witnesses Sel
  have hExact:∃h₀:1*p≤l,∃T₀:ActualH4SelectedTest Sel 1 h₀,
      HEq T₀ (R).selected.first∧
      (∀x:TL,(k,x.val)∉T₀.Test.corner)∧
      ∀x:TL,Nonempty (ActualH4SelectedGap Sel 1 h₀ T₀ x):=by
    have aux (t : ℕ) (he : t = p) : ∃h₀:t≤l,∃T₀:ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect t h₀ (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x 1,
        HEq T₀ (R).selected.first∧(∀x:TL,(k,x.val)∉T₀.Test.corner)∧
        ∀x:TL,Nonempty (ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
          (R).D (R).Mrect t h₀ (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x T₀
          ⟨(k,x.val),((R).selected.sub x.property).1.1⟩) := by
      subst t
      exact ⟨(R).selected.h₀,(R).selected.first,HEq.rfl,hn₀,hg₀⟩
    exact aux (1*p) (one_mul p)
  obtain ⟨h₀,T₀,hFirst,hNo₀,hGap₀⟩:=hExact
  let Gap₀:∀x:TL,ActualH4SelectedGap Sel 1 h₀ T₀ x:=fun x=>Classical.choice (hGap₀ x)
  let Gap₁:∀x:TL,ActualH4SelectedGap Sel (R).selected.s (R).selected.h₁ (R).selected.second x:=
    fun x=>Classical.choice (hg₁ x)
  obtain ⟨L₀⟩:=actual_H4_lag_specific_exists Sel 1 h₀ T₀ Gap₀ hNo₀ hδ hδ1
  obtain ⟨L₁⟩:=actual_H4_lag_specific_exists Sel (R).selected.s (R).selected.h₁ (R).selected.second Gap₁ hn₁ hδ hδ1
  have hQ:T.q (j+i+2)=Sel.T'.relative (i+1):=by
    rw[Sel.Rel.relative]
    congr 1
    omega
  have hDiv:T.q (j+i+2)∣(R).selected.s:=by rw[hQ];exact (R).selected.div
  have hLower:3*T.q (j+i+2)+10≤(R).selected.s:=by rw[hQ];exact (R).selected.long
  have hUpper:(R).selected.s<4*T.q (j+i+2)+10:=by rw[hQ];exact (R).selected.short
  have hMax:4*T.q (j+i+2)+10≤10*b:=by rw[hQ];exact (R).selected.maxTime
  have hS₁:(R).selected.s≤10*b:=hUpper.le.trans hMax
  have hS₀:1≤10*b:=by omega
  have hShort₀:1≤4*T.q (j+i+2)+10:=by omega
  have hPos₁:0<(R).selected.s:=by omega
  obtain ⟨St₀⟩:=actual_H4_native_stage_exact_lag_specific Sel 1 h₀ T₀ Gap₀ L₀
    hED hc hb hδ hδ1 hS₀ hShort₀
  obtain ⟨St₁⟩:=actual_H4_native_stage_exact_lag_specific Sel (R).selected.s (R).selected.h₁ (R).selected.second Gap₁ L₁
    hED hc hb hδ hδ1 hS₁ hUpper.le
  obtain ⟨F⟩:=actual_original_fat_stage_packet (X.G (j+i)) (X.G (j+i+1)) hED hc
  obtain ⟨Root⟩:=actual_H4_fat_root_data_exists Sel F hED hc
  obtain ⟨hNon,_⟩:=actual_H4_selected_reference_inputs Sel hδ hδ1 p
  obtain ⟨Both⟩:=actual_H4_two_native_ready Sel F Root 1 h₀ T₀ Gap₀ L₀ (R).selected.s
    (R).selected.h₁ (R).selected.second Gap₁ L₁ St₀ St₁ hED hc one_pos hPos₁ hNon
  exact ⟨⟨h₀,T₀,hFirst,Gap₀,Gap₁,L₀,L₁,St₀,St₁,F,Root,Both,
    Fin.ext (St₀.phaseExact.trans Root.nearIndex.symm),
    Fin.ext (St₁.phaseExact.trans Root.nearIndex.symm),hDiv,hLower,hUpper,hMax⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
