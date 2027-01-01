/- At a selected full-period depth, the returned actual essential
gap lies in the SAME original canonical whole class. Use the
literal jointRoute of the pre-measurement tag: its genuine model
center returns to the fixed selected newest star, and the primary
physical endpoint indices return to themselves. Exact H1
star-pair uniqueness (including reversal) therefore identifies the
whole canonical class. Its orientation is then forced by the
distinct actual endpoints. No arbitrary returned class assumption. -/
module
public import GeneralMultibrot.ActualB13H4LagFatHalf
public import GeneralMultibrot.ActualB13H4SharedCanonicalTargetSection
public import GeneralMultibrot.ActualDLH4ActualCommonTwoBetaRefsHostSections
public import GeneralMultibrot.ActualB13H4SelectedReferenceInputs
public import GeneralMultibrot.ActualB13H4ArbitraryLagEmbeddedInclusion
public import GeneralMultibrot.ActualDLH4NativeMeasuredCenter
public import GeneralMultibrot.ActualB13H4CommonFineArcFromProperSquares
public import GeneralMultibrot.ActualB13H4LagH1UnorderedStarPair
public import GeneralMultibrot.ActualALConcreteDepthTags
public import GeneralMultibrot.ActualALDepthFixedCenterMetric
public import GeneralMultibrot.ActualB13H4SameSheetProperSlide
public import GeneralMultibrot.ParameterRaysCore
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

/-- One literal common target section and old host rings for the
two selected physical depths. No new target chart per side. -/
structure ActualH4TargetCommon where
  Lstar:ℂ→ℂ
  openStar:IsOpen Ω
  connStar:IsPreconnected Ω
  starCenter:w∈Ω
  Lc:ContinuousOn Lstar Ω
  Lm:MapsTo Lstar Ω (CanonicalQuadCore.S (k₀ (b₀).e))
  Le:∀z∈Ω,Q₀ (b₀).e (Lstar z)=z
  Bnear:RingCoordinates O₀ K₀
  Bfar:RingCoordinates O₁ K₁
  Tnear:EndTransport Bnear.P (Q₀ (b₀).e) id Bnear.h (k₀ (b₀).e)
  Tfar:EndTransport Bfar.P (Q₀ (b₀).f) id Bfar.h (k₀ (b₀).f)
  sectorNear:∀z∈Ω∩(O₀\K₀),Lstar z∈Tnear.T '' CanonicalQuadCore.S Bnear.h
  sectorFar:∀z∈Ω∩(O₁\K₁),Lstar z∈((b₀).T'∘Tfar.T) '' CanonicalQuadCore.S Bfar.h

variable (F:OriginalFatStagePacket (hd:=hd) (X.G (j+i)).R (X.G (j+i+1)).R)
variable (Droot:ActualH4FatRootData Sel F)
variable (s:ℕ)(ht:s*(towerPeriod 1 Sel.T'.relative (i+1))≤(Par.S*(towerPeriod 1 Sel.T'.relative (i+1))))
    (Tst:ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x s)
    (Gap:∀x:(transverse Sel.selection.selected.Ret Sel.selection.selected.k),ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x Tst
        ⟨((Sel.selection.selected.k),x.val),((Sel.selection).selected.sub x.property).1.1⟩)
variable (L:ActualH4LagSpecific Sel s ht Tst Gap)
variable (Pair:ActualH4LagFatPair Sel s ht Tst Gap L F Droot)

/-- Per-depth ζ has the same old physical reference center in
the shared Lstar and is calibrated to the already selected a. -/
structure ActualH4LagTarget (Q:ActualH4TargetCommon Sel) where
  ζ:ProperIdealPath (k₀ (b₀).e) 0 (k₀ (b₀).e) univ (b₀).J
  anchor:ζ.path (H4half 1)=Q.Lstar w
  nearTrace:∀t:I,0<t→Q₀ (b₀).e (ζ.path (H4half t))=Pair.near.Λsewn t
  farTrace:∀t:I,0<t→Q₀ (b₀).e (ζ.path (H4farHalf t))=Pair.far.Λsewn t
  centerPin:Tst.S.S.P L.a.e (L.Cnear.R (Q.Lstar w))=(Tst.At.fixed L.v).z L.sheet

variable (s₁:ℕ)(ht₁:s₁*(towerPeriod 1 Sel.T'.relative (i+1))≤(Par.S*(towerPeriod 1 Sel.T'.relative (i+1))))
    (Tst₁:ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s₁*(towerPeriod 1 Sel.T'.relative (i+1))) ht₁ (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x s₁)
    (Gap₁:∀x:(transverse Sel.selection.selected.Ret Sel.selection.selected.k),ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s₁*(towerPeriod 1 Sel.T'.relative (i+1))) ht₁ (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x Tst₁
        ⟨((Sel.selection.selected.k),x.val),((Sel.selection).selected.sub x.property).1.1⟩)
variable (L₁:ActualH4LagSpecific Sel s₁ ht₁ Tst₁ Gap₁)
variable (Pair₁:ActualH4LagFatPair Sel s₁ ht₁ Tst₁ Gap₁ L₁ F Droot)

theorem actual_H4_shared_target_for_literal_pairs:
    ∃Q:ActualH4TargetCommon Sel,
      Nonempty (ActualH4LagTarget Sel F Droot s ht Tst Gap L Pair Q)∧
      Nonempty (ActualH4LagTarget Sel F Droot s₁ ht₁ Tst₁ Gap₁ L₁ Pair₁ Q):=by
  classical
  let Ref₀:=L.canonicalRef Sel s ht Tst Gap
  let Ref₁:=L₁.canonicalRef Sel s₁ ht₁ Tst₁ Gap₁
  have hu:(B).H ((F.C Droot.near).H.symm ((F.fat Droot.near).V 1).x)∈K₀:=
    mem_image_of_mem (B).H Pair.near.Λstart
  have hv:(B).H ((F.C Droot.far).H.symm ((F.fat Droot.far).V 1).x)∈K₁:=
    mem_image_of_mem (B).H Pair.far.Λstart
  have hRef₀x:Ref₀.x=(R).x:=L.canonicalRef_x Sel s ht Tst Gap
  have hRef₁x:Ref₁.x=(R).x:=L₁.canonicalRef_x Sel s₁ ht₁ Tst₁ Gap₁
  obtain ⟨Lo,Lc,Lm,Le,hRef₀,hRef₁,Bnear,Bfar,Tnear,Tfar,hSector₀,hSector₁,ζ₀,ζ₁,hA₀,hA₁,hN₀,hN₁,hF₀,hF₁⟩:=
    actual_H4_actual_common_two_beta_refs_and_host_sections Sel.A Sel.Rel Sel.P Sel.U₁ Sel.Z Sel.C₁
      (R).H1.L₀ (R).H1.L₁ (R).H1.J (R).a (R).H1.C Ref₀ Ref₁ hu hv
      Pair.near.Λsewn Pair₁.near.Λsewn Pair.far.Λsewn Pair₁.far.Λsewn
      Pair.near.target Pair₁.near.target Pair.far.target Pair₁.far.target
  obtain ⟨hΩo,hΩs,_,hwΩ,_,_,_,_,_,_⟩:=actual_AL_lag_H1_physical_star_chart Sel.A Sel.Rel Sel.P Sel.U₁
    Sel.Z Sel.C₁ (R).H1.L₀ (R).H1.L₁ (R).H1.J (R).H1.C Ref₀.x Ref₀.ξm Ref₀.ξs Ref₀.star Ref₀.embed
  let Q:ActualH4TargetCommon Sel:=⟨Lo,hΩo,hΩs.isPathConnected.isConnected.isPreconnected,hwΩ,
    Lc,Lm,Le,Bnear,Bfar,Tnear,Tfar,hSector₀,hSector₁⟩
  let t₀:I:=⟨1/2,by norm_num,by norm_num⟩
  have ht₀:t₀∈Ioo (0:I) 1:=by
    change (0:ℝ) < 1/2 ∧ 1/2 < (1:ℝ)
    norm_num
  have hξ₀:Ref₀.ξs t₀∈Ω:=by
    rw[Ref₀.embed _ ht₀]
    exact mem_image_of_mem _ (mem_image_of_mem _ (Ref₀.star _ ht₀))
  have hξ₁:Ref₁.ξs t₀∈Ω:=by
    rw[Ref₁.embed _ ht₀]
    exact mem_image_of_mem _ (mem_image_of_mem _ (Ref₁.star _ ht₀))
  have hp₀:Lo (Ref₀.ξs t₀)=L.Lstar (Ref₀.ξs t₀):=by
    rw[hRef₀ _ ht₀]
    change L.ζ.path t₀=L.Lstar ((L.canonicalRef Sel s ht Tst Gap).ξs t₀)
    rw[L.canonicalRef_source Sel s ht Tst Gap,L.LstarRef _ ht₀]
  have hp₁:Lo (Ref₁.ξs t₀)=L₁.Lstar (Ref₁.ξs t₀):=by
    rw[hRef₁ _ ht₀]
    change L₁.ζ.path t₀=L₁.Lstar ((L₁.canonicalRef Sel s₁ ht₁ Tst₁ Gap₁).ξs t₀)
    rw[L₁.canonicalRef_source Sel s₁ ht₁ Tst₁ Gap₁,L₁.LstarRef _ ht₀]
  have hPin₀: Tst.S.S.P L.a.e (L.Cnear.R (Q.Lstar w))=(Tst.At.fixed L.v).z L.sheet:=
    (actual_H4_transport_center_pin_to_common_target_section Tst.S.S.S Sel.Rel.marked.B.S.S L.a b₀ L.Cnear
      Q.connStar Q.Lc L.LstarD.continuousOn Q.Lm L.LstarM Q.Le L.LstarProj hξ₀ Q.starCenter hp₀ L.centerPin).2
  have hPin₁: Tst₁.S.S.P L₁.a.e (L₁.Cnear.R (Q.Lstar w))=(Tst₁.At.fixed L₁.v).z L₁.sheet:=
    (actual_H4_transport_center_pin_to_common_target_section Tst₁.S.S.S Sel.Rel.marked.B.S.S L₁.a b₀ L₁.Cnear
      Q.connStar Q.Lc L₁.LstarD.continuousOn Q.Lm L₁.LstarM Q.Le L₁.LstarProj hξ₁ Q.starCenter hp₁ L₁.centerPin).2
  exact ⟨Q,⟨⟨ζ₀,hA₀,hN₀,hF₀,hPin₀⟩⟩,⟨⟨ζ₁,hA₁,hN₁,hF₁,hPin₁⟩⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
