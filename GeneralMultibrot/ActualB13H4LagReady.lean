/- Actual proper reference and all raw leaf pins on the SAME chosen
fine arc and retained shared old target section; no new F or Pal. -/
module
public import GeneralMultibrot.ActualB13H4SharedTargetForLiteralPairs
public import GeneralMultibrot.ActualB13H4CenteredInclusionFromLiteralHalves
public import GeneralMultibrot.ActualB13H4SelectedRawFamilyInclusionPin
public import GeneralMultibrot.ActualDLH4PeriodicFineWholeHost
public import GeneralMultibrot.ActualDLH4SelectedEmbeddedHost
public import GeneralMultibrot.ActualDLH4ActualInclusionDomain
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
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
open GeneralMultibrot.CanonicalJointOpenLift (linePt)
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
variable (Pair:ActualH4LagFatPair Sel s ht Tst Gap L F Droot)


variable (Q:ActualH4TargetCommon Sel)
variable (Tar:ActualH4LagTarget Sel F Droot s ht Tst Gap L Pair Q)
local notation "P₀" => Tst.S.S.P
local notation "h₀" => Tst.S.S.h
local notation "Inc" => GeneralMultibrot.ActualNestedFilledEndInclusion.NestedInclusion.G (Sel.A.time.incAt 0 (s*p) (Nat.zero_le _))
local notation "Fret" => Tst.S.R.G
local notation "W₀" => O₀\K₀
local notation "W₁" => O₁\K₁

/-- This is the exact once-selected pin consumed by the raw native
decision, before discarding any later small corner subset. -/
structure ActualH4LagReady where
  π:ProperIdealPath (h₀ L.a.e) 0 (h₀ L.a.e) univ L.a.J
  πNear:∀t:I,0<t→P₀ L.a.e (π.path (H4half t))=Pair.near.Γsewn t
  πFar:∀t:I,0<t→P₀ L.a.e (π.path (H4farHalf t))=Pair.far.Γsewn t
  πRet:∀t∈Ioo (0:I) 1,L.Cnear.T (π.path t)=Tar.ζ.path t
  Jg:ℂ→ℂ
  JgD:DifferentiableOn ℂ Jg (CanonicalQuadCore.S (h₀ L.a.e))
  JgM:MapsTo Jg (CanonicalQuadCore.S (h₀ L.a.e)) (CanonicalQuadCore.S (k₀ (b₀).e))
  JgProj:∀z∈CanonicalQuadCore.S (h₀ L.a.e),Q₀ (b₀).e (Jg z)=Inc (P₀ L.a.e z)
  JgCenter:Jg (π.path (H4half 1))=L.Cnear.T (π.path (H4half 1))
  r₀:ℝ
  r₁:ℝ
  hr₀:r₀∈Ioo 0 (h₀ L.a.e)
  hr₁:r₁∈Ioo 0 (h₀ L.a.f)
  JgLowNear:∀z∈CanonicalQuadCore.S r₀,Jg z∈Q.Tnear.T '' CanonicalQuadCore.S Q.Bnear.h
  JgLowFar:∀z∈CanonicalQuadCore.S r₁,Jg (L.a.T' z)∈((b₀).T'∘Q.Tfar.T) '' CanonicalQuadCore.S Q.Bfar.h
  tails:∀α:ProperIdealPath (h₀ L.a.e) 0 (h₀ L.a.e) univ L.a.J,
      (∀ᶠ r in 𝓝[>] (0:ℝ),Jg ((actualProperPath α).extend r)∈Q.Tnear.T '' CanonicalQuadCore.S Q.Bnear.h)∧
      (∀ᶠ r in 𝓝[<] (1:ℝ),Jg ((actualProperPath α).extend r)∈((b₀).T'∘Q.Tfar.T) '' CanonicalQuadCore.S Q.Bfar.h)
  rawPin:∀x:TL,∀r∈Ioo (0:I) 1,Jg ((L.α x).path r)=
    ((R).Mrect k).M.R.Φ (linePt x.val (((Gap x).st.1:ℝ)+(r:ℝ)*(((Gap x).st.2:ℝ)-((Gap x).st.1:ℝ)))+1)

theorem actual_H4_lag_ready_from_shared_section:
    Nonempty (ActualH4LagReady Sel F Droot s ht Tst Gap L Pair Q Tar):=by
  classical
  have hY:physicalDomain (B).D (fun idx=>(B).H ''relativeCoarsePhysical Sel.A Sel.Rel idx)=
      (B).D\(B).H ''relativeCoarseUnion Sel.A Sel.Rel:=by simp [physicalDomain,relativeCoarseUnion,image_iUnion]
  have incd:= (Sel.A.time.incAt 0 (s*p) (Nat.zero_le _)).diff.mono
      (show actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S⊆(Sel.A.time.A (s*p)).D from sdiff_subset)
  have incm:=actual_H4_actual_inclusion_domain Sel.A Sel.Rel (s*p) Tst.S
  obtain ⟨hO₀o,_,_,_,hW₀Y,_⟩:=actual_H4_selected_embedded_host Sel.A Sel.Rel Sel.P Sel.U₁
    Sel.Z Sel.C₁ (R).H1.L₀ (R).H1.L₁ (R).H1.J near
  obtain ⟨hO₁o,_,_,_,hW₁Y,_⟩:=actual_H4_selected_embedded_host Sel.A Sel.Rel Sel.P Sel.U₁
    Sel.Z Sel.C₁ (R).H1.L₀ (R).H1.L₁ (R).H1.J far
  have hW₀o:IsOpen W₀:=hO₀o.sdiff ((Sel.Rel.marked.coarse.compact near).image (B).H.continuous).isClosed
  have hW₁o:IsOpen W₁:=hO₁o.sdiff ((Sel.Rel.marked.coarse.compact far).image (B).H.continuous).isClosed
  have hNear:actualFlower Sel.Rel.packet.Child.L (Sel.Rel.packet.r near)⊆Tst.S.P.D L.lo:=
    Pair.near.inflated
  have hFar:actualFlower Sel.Rel.packet.Child.L (Sel.Rel.packet.r far)⊆Tst.S.P.D L.hi:=
    Pair.far.inflated
  obtain ⟨r₀,hr₀,hP₀⟩:=actual_H4_periodic_fine_native_low_host Sel.A Sel.Rel Sel.P Sel.U₁
    Sel.Z Sel.C₁ (R).H1.L₀ (R).H1.L₁ (R).H1.J s L.Lt Tst.S near L.lo hNear Pair.near.index
  obtain ⟨r₁,hr₁,hP₁⟩:=actual_H4_periodic_fine_native_low_host Sel.A Sel.Rel Sel.P Sel.U₁
    Sel.Z Sel.C₁ (R).H1.L₀ (R).H1.L₁ (R).H1.J s L.Lt Tst.S far L.hi hFar Pair.far.index
  rw[←L.ae] at hr₀ hP₀
  rw[←L.af] at hr₁ hP₁
  obtain ⟨π,hπ₀,hπ₁,hπRet,Jg,Jd,Jm,Je,hMid,hLow₀,hLow₁,hTail⟩:=
    actual_H4_centered_inclusion_from_literal_halves Tst.S.S.S Sel.Rel.marked.B.S.S L.a b₀
      incd (hY.symm ▸ incm) Tst.S.f Tst.S.cover L.Cnear L.Cfar L.square Tar.ζ
      Pair.near.Γsewn Pair.far.Γsewn Pair.near.source Pair.far.source
      (fun t ht=>(Pair.near.ret t).trans (Tar.nearTrace t ht).symm)
      (fun t ht=>(Pair.far.ret t).trans (Tar.farTrace t ht).symm)
      Pair.near.inc Pair.far.inc
      Q.Bnear.chart.af Q.Bfar.chart.af hW₀o (hW₀Y.trans hY.symm.subset) hW₁o (hW₁Y.trans hY.symm.subset)
      Q.Tnear.d Q.Tnear.m Q.Tnear.c Q.Tfar.d Q.Tfar.m Q.Tfar.c
      Q.openStar Q.Lc Q.Lm Q.Le Q.starCenter Tar.anchor Tar.centerPin L.inclusionPin
      Q.sectorNear Q.sectorFar hr₀ hr₁ hP₀ hP₁
  exact ⟨⟨π,hπ₀,hπ₁,hπRet,Jg,Jd,Jm,Je,hMid,r₀,r₁,hr₀,hr₁,hLow₀,hLow₁,hTail,
    actual_H4_selected_raw_family_inclusion_pin Sel s ht Tst Gap L.Lt L.a L.lo L.hi
      L.ae L.af L.labels L.α L.raw Jd.continuousOn Jm Je Q.Bnear Q.Bfar Q.Tnear Q.Tfar
      hr₀ hr₁ hLow₀ hLow₁ hTail⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
