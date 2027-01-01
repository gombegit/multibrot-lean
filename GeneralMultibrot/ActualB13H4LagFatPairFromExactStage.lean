/- The actual native earlier end already selected for the same lag
provides one physical material neighborhood for its two Fat halves.
Only a proved equality of absolute return exponents is used. -/
module
public import GeneralMultibrot.ActualB13H4LagFatHalf
public import GeneralMultibrot.ActualB13H4NativeStageExactLagSpecific
public import GeneralMultibrot.ActualDLH4CommonParentMaterialsBeforeReference
public import GeneralMultibrot.ActualB13H4SelectedReferenceInputs
public import GeneralMultibrot.ActualDynamicalBoettcher
public import GeneralMultibrot.ActualPhaseAGlobalStarWidths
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
open GeneralMultibrot.ActualPhaseAGlobalStarWidths (flowerComplement)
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

variable (St:ActualH4NativeStageExact Sel s ht Tst Gap L)
local notation "Gp" => X.G (j+i)
local notation "Gn" => X.G (j+i+1)
local notation "t" => towerPeriod 1 T.q (j+i+2)*s
local notation "t'" => s*T.q (j+i+1)*towerPeriod 1 T.q (j+i+1)
local notation "f" => (criticalIter d c)

theorem actual_H4_lag_fat_pair_from_exact_chosen_Aprev
    (hED:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)
    (hs:0<s)(hNon:(TL).Nonempty):
    ∃P:ActualH4LagFatPair Sel s ht Tst Gap L F Droot,
      P.near.mat⊆St.Aprev.V∧P.far.mat⊆St.Aprev.V:=by
  classical
  have hPhase:St.phase=Droot.near:=Fin.ext (St.phaseExact.trans Droot.nearIndex.symm)
  have hParent:actualFlower (Gn).R.L Droot.near⊆actualFlower (Gp).R.L St.parent:=
    hPhase ▸ St.parentIn
  have hBase:actualFlower (Gn).R.L Droot.near⊆(X.G j).K 0:=by
    rw[←hPhase,←St.baseEq]
    exact Sel.Rel.marked.coarseSub near
  have hRoot:(F.C Droot.near).H.symm F.β=(F.C Droot.far).H.symm F.β:=
    Droot.nearFat.symm.trans Droot.farFat
  have hTime:t=t':=by
    rw[show j+i+2=(j+i+1)+1 by omega,towerPeriod]
    ring
  let Aprev':FilledEnd ((f^[t'])⁻¹'flowerComplement (Gp).R.L 1)
      (connectedComponentIn ((f^[t'])⁻¹'actualFlower (Gp).R.L St.parent) ((f^[St.parent.val]) (Gp).y)):=
    hTime ▸ St.Aprev
  obtain ⟨hC0,W,hW,hCW,hWA,hWt,hW0,hEmbT,hEmb0⟩:=
    actual_H4_common_parent_materials_before_reference (i:=i) (T':=Sel.T') Sel.A hED Gp Gn F Droot.near Droot.far
      St.parent hParent hBase hRoot s L.Lt (R).H1.L₀ Aprev'
  have castV (u v:ℕ)(e:u=v)
      (Z:FilledEnd ((f^[u])⁻¹'flowerComplement (Gp).R.L 1)
        (connectedComponentIn ((f^[u])⁻¹'actualFlower (Gp).R.L St.parent) ((f^[St.parent.val]) (Gp).y))):
      (e ▸ Z : FilledEnd ((f^[v])⁻¹'flowerComplement (Gp).R.L 1)
        (connectedComponentIn ((f^[v])⁻¹'actualFlower (Gp).R.L St.parent) ((f^[St.parent.val]) (Gp).y))).V=Z.V:=by
    cases e
    rfl
  have hAV:Aprev'.V=St.Aprev.V:=castV t t' hTime St.Aprev
  obtain ⟨P,hN,hF⟩:=actual_H4_lag_fat_pair_from_material_neighborhood Sel s ht Tst Gap L F Droot
    hc hs hNon hW hCW hC0 hWt hW0 hEmbT hEmb0
  exact ⟨P,hN.symm ▸ (hAV ▸ hWA),hF.symm ▸ (hAV ▸ hWA)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
