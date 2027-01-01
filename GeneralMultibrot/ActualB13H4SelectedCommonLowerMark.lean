/- Exact common old lower mark in the canonical old strip: the
two literal target halves may use different local native rings.
A single genuine physical ambient containing BOTH is used only
to prove equality of their canonical real mark, not to manufacture
an additional shift or replace either actual native ring. -/
module
public import GeneralMultibrot.ActualB13H4SelectedPrepared
public import GeneralMultibrot.ActualB13H4SelectedTwoDepthCommonAmbient
public import GeneralMultibrot.ActualDLH4FixedFatCommonTargetLower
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



variable (Prep:ActualH4SelectedPrepared Sel)
local notation "P₀" => Prep.Both.Pair₀
local notation "P₁" => Prep.Both.Pair₁
local notation "Tar₀" => Prep.Both.Target₀
local notation "Tar₁" => Prep.Both.Target₁
local notation "B₀" => Sel.A.time.A 0
local notation "b₀" => Sel.selection.a k
local notation "Q" => Sel.Rel.marked.B.S.P
local notation "Gn" => X.G (j+i+1)

theorem actual_H4_selected_common_lower_mark(hc:c∈RepellingInfinite d):
    ((Tar₀).ζ.path 0).re=((Tar₁).ζ.path 0).re:=by
  classical
  let Extra:Set ℂ:=range (P₀).near.Λ∪range (P₁).near.Λ
  have hExtra:Bornology.IsBounded Extra:=
    (isCompact_range (P₀).near.Λ.continuous).isBounded.union (isCompact_range (P₁).near.Λ.continuous).isBounded
  obtain ⟨V,hJV,hVo,hVb,hVf,hR₀V,hR₁V,hTV,hA₀V,hA₁V,hCV,hExtV,hPh,Ao,RAo,Eg,Do₀,Do₁,Told,N₀,N₁⟩:=
    actual_H4_selected_two_depth_common_ambient Sel 1 (R).selected.s Prep.h₀ (R).selected.h₁
      Prep.T₀ (R).selected.second Prep.Gap₀ Prep.Gap₁ Prep.L₀ Prep.L₁ Prep.St₀ Prep.St₁ hc Prep.F hExtra
  let Λ₀:Path ((Prep.F.C Prep.St₀.phase).H.symm ((Prep.F.fat Prep.St₀.phase).V 1).x)
      ((Prep.F.C Prep.St₀.phase).H.symm Prep.F.β):=
    (P₀).near.Λ.cast (by rw[Prep.shortPhase]) (by rw[Prep.shortPhase])
  let Λ₁:Path ((Prep.F.C Prep.St₀.phase).H.symm ((Prep.F.fat Prep.St₀.phase).V 1).x)
      ((Prep.F.C Prep.St₀.phase).H.symm Prep.F.β):=
    (P₁).near.Λ.cast (by rw[Prep.shortPhase]) (by rw[Prep.shortPhase])
  have hΛ₀:∀r:I,0<r→Λ₀ r∈(Prep.F.C Prep.St₀.phase).H.symm ''((Prep.F.fat Prep.St₀.phase).V 1).reg∩V:=by
    intro r hr
    refine ⟨?_,hExtV (Or.inl ⟨r,rfl⟩)⟩
    rw [show Λ₀ r = (P₀).near.Λ r from rfl, Prep.shortPhase]
    exact (P₀).near.Λreg r hr
  have hΛ₁:∀r:I,0<r→Λ₁ r∈(Prep.F.C Prep.St₀.phase).H.symm ''((Prep.F.fat Prep.St₀.phase).V 1).reg∩V:=by
    intro r hr
    refine ⟨?_,hExtV (Or.inr ⟨r,rfl⟩)⟩
    rw [show Λ₁ r = (P₁).near.Λ r from rfl, Prep.shortPhase]
    exact (P₁).near.Λreg r hr
  have hP₀:∀r:I,0<r→(B₀).Q (Q (b₀).e ((Tar₀).ζ.path (H4half r)))=Λ₀ r:=by
    intro r hr
    rw[(Tar₀).nearTrace r hr,(P₀).near.Λsew]
    exact (B₀).QH ((P₀).near.matIn0 ((P₀).near.matPath r hr).2)
  have hP₁:∀r:I,0<r→(B₀).Q (Q (b₀).e ((Tar₁).ζ.path (H4half r)))=Λ₁ r:=by
    intro r hr
    rw[(Tar₁).nearTrace r hr,(P₁).near.Λsew]
    exact (B₀).QH ((P₁).near.matIn0 ((P₁).near.matPath r hr).2)
  have hβpin:(Tar₀).ζ.path (H4half 1)=(Tar₁).ζ.path (H4half 1):=
    (Tar₀).anchor.trans (Tar₁).anchor.symm
  have hq:2≤T.q (j+i+2):=(T.stage (j+i+2)).S.q_ge
  exact actual_H4_fixed_fat_common_target_lower Prep.F Prep.St₀.phase hq Prep.St₀.fineEq
    (Prep.St₀.baseEq ▸ Prep.St₀.baseIn)
    ((Gn).compact Prep.St₀.phase) ((Gn).conn Prep.St₀.phase) ((Gn).nontrivial Prep.St₀.phase).nonempty
    hVo hVb hVf hCV Λ₀ Λ₁ hΛ₀ hΛ₁ Ao RAo Sel.Rel.marked.B.S.S b₀ Eg (Tar₀).ζ (Tar₁).ζ
    hP₀ hP₁ hβpin

end GeneralMultibrot.ActualNormalizedFilledEnd
