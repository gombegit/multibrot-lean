/- Exact same original endpoints at arbitrary rotation time. Source-only. -/
module
public import GeneralMultibrot.ActualALOriginalWholeStarEndpoints
public import GeneralMultibrot.ActualALRotationLiteralPrimaryNames
public import GeneralMultibrot.ActualALZeroTimeDistinctPrimary
public import GeneralMultibrot.ActualALOldStarHostCapacity
public import GeneralMultibrot.ActualALInnerFixedStarHost
public import GeneralMultibrot.ActualALRelativePalettePrimary
public import GeneralMultibrot.ActualDLH4PhysicalRingTransports
public import GeneralMultibrot.ActualALModelSeparatorVisit
public import GeneralMultibrot.ActualALFixedRegistryLiteralMetricRoute
public import GeneralMultibrot.ActualALMeasuredH1GapDispatch
public import GeneralMultibrot.ActualALMeasuredOrientedLiteralIdentity
public import GeneralMultibrot.ActualALFixedCanonicalStarRegistry
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ActualALWideSheetMiddleLines GeneralMultibrot.ActualALWideSheetEndCensus
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALWideSheetAtlas GeneralMultibrot.ActualALPhysicalCornerMass
open GeneralMultibrot.ActualALCoherentEscapeInitialData
open GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualALModelSeparatorVisit
open GeneralMultibrot.ActualALModelInverseStarGeometry GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualSeparatorPullback GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarPathClassification
open GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualALInnerFixedStarHost GeneralMultibrot.ActualALSheetMetricAggregate
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4100000
local notation "Ipar" => Ioo (0:ℝ) 1

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)(B:ActualCoarseAtlas A M P Z)
    (U:RelativeFineTimeData A M 1)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (hp:3≤towerPeriod 1 T'.relative (i+1))
    {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))
    (time:ℕ)
local notation "p₀" => towerPeriod 1 T'.relative (i+1)
local notation "t" => time
local notation "P₀" => M.marked.B.S.P
local notation "h₀" => M.marked.B.S.h
local notation "B₀" => A.time.A 0
local notation "Bₛ" => A.time.A t
local notation "B_l" => A.time.A l
local notation "K_b" => relativeCoarsePhysical A M
variable [NeZero (towerPeriod 1 T'.relative (i+1))]
variable (ht:(time)≤l)
    (Q₁:HorizontalInitialData (A.time.A (time)) (A.time.A 0) (A.time.incAt 0 (time) (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (Q₂:HorizontalInitialData (A.time.A l) (A.time.A 0) (A.time.incAt 0 l (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (R:∀w:Fin (l+1),AllTimePieceReturn A M l w.val)
    (H1:MeasuredActualH1Family A M P Z B U C₁ hp D Q₂.Lift R)
    (S:RelativeFineTimeData A M (time))
local notation "Xf" => actualSewnFineDomain A M t S
local notation "Kf" => fun j:Fin S.P.m=>actualSewnFineHole A M t S j

variable (Good:Set (Fin m×ℝ))
    (Leaf:∀ell:Good,CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell.val)
    (Wset:Finset (Fin m))(hw:∀k:Wset,5<(Mrect k.val).M.R.W)
    (hW:∀k:Fin m,5<(Mrect k).M.R.W→k∈Wset)
    (Bsheet:WideSheetFamily (X:=(actualSewnFineDomain A M (time) S)) (F:=S.R.G) (e:=d^(time)) a Mrect Wset)

variable (At:DepthClassAtlas A M P Z B U C₁ hp D Mrect (time) ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet)
  (Mid:∀k:Wset,MiddleLines (Mrect k.val))
  (Ends:SheetEndLabels a Mrect Wset Bsheet Mid (fun j:Fin S.P.m=>actualSewnFineHole A M (time) S j) S.P.index)
local notation "Mod" => A.support.J∘(GeneralMultibrot.ActualFilledEndData.FilledEnd.Q Bₛ)
local notation "Corner" => cornerBadOriented (X:=Xf) (F:=S.R.G) a D Mrect Wset Q₁.Lift Good At.Reg0



local notation "g" => criticalIter d A.support.a
local notation "Xm" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.X (M.Z i))
local notation "St" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))
local notation "Disk" => actualStarDisk St H1.C


local notation "Bmodel" => actualFlower (GeneralMultibrot.ActualGRLocalReturnShrink.MarkedReturnData.L (GeneralMultibrot.ActualALBoundedModelCellTower.ControlledStage.P (M.S (i+1))))

theorem actual_AL_original_whole_model_endpoints_at_time {ell:Fin m×ℝ}(he:ell∈Good)
    (Q:OriginalWholeStar A M P Z B U C₁ hp D Q₂ R H1 ell.1)
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hl:18*m*b^2+3*(p₀+1)*b^2≤l)
    (γm:C(I,ℂ))(hγm:∀r,γm r=Mod (At.γ ell r)):
    γm 0∈Bmodel Q.near∧γm 1∈Bmodel Q.far∧
    ∃l₀ l₁:Fin S.P.m,S.P.index l₀=((finRotate p₀:Fin p₀→Fin p₀)^[t]) Q.near∧S.P.index l₁=((finRotate p₀:Fin p₀→Fin p₀)^[t]) Q.far∧
      relativeCoarsePhysical A M Q.near⊆S.P.D l₀∧relativeCoarsePhysical A M Q.far⊆S.P.D l₁∧
      At.γ ell 0∈Kf l₀∧At.γ ell 1∈Kf l₁:=by
  obtain ⟨hNe,_,_,h0,h1⟩:=MeasuredActualH1Family.whole_distinct A M P Z B U C₁ hp D Q₂.Lift R H1 hl (Leaf ⟨ell,he⟩) (Mrect ell.1) (hR ell.1)
    Q.near Q.far Q.nearEq Q.farEq
  have hCap(k:Fin p₀)(r:I)(hr:(Leaf ⟨ell,he⟩).γ r∈(A.time.A l).H '' K_b k):At.γ ell r∈(A.time.A t).H '' K_b k:=by
    obtain ⟨z,hz,hEq⟩:=hr
    let Inc:=A.time.incAt t l ht
    have hO:z∈Inc.O:=Inc.KO (G.nested_caps (Nat.zero_le _) (M.marked.coarseSub k hz))
    refine ⟨z,hz,?_⟩
    rw [At.pathEq ⟨ell,he⟩]
    change (A.time.A t).H z=Inc.G ((Leaf ⟨ell,he⟩).γ r)
    rw [←hEq,Inc.phys z hO]
  have hModel(k:Fin p₀)(r:I)(hr:At.γ ell r∈(A.time.A t).H ''K_b k):γm r∈Bmodel k:=by
    obtain ⟨z,hz,he'⟩:=hr
    rw [hγm,←he']
    change A.support.J ((A.time.A t).Q ((A.time.A t).H z))∈Bmodel k
    have hQ:(A.time.A t).Q ((A.time.A t).H z)=z:=
      (A.time.A t).QH ((A.time.A t).KV (G.nested_caps (Nat.zero_le _) (M.marked.coarseSub k hz)))
    rw [hQ]
    exact (M.packet.Cimg k).le (mem_image_of_mem _ hz)
  have hr0:=hCap Q.near 0 h0
  have hr1:=hCap Q.far 1 h1
  have hPr:=actual_AL_arbitrary_time_primary_palette A M t S
  obtain ⟨l₀,hl₀,hK₀⟩:=hPr Q.near
  obtain ⟨l₁,hl₁,hK₁⟩:=hPr Q.far
  exact ⟨hModel _ _ hr0,hModel _ _ hr1,l₀,l₁,hl₀,hl₁,hK₀,hK₁,image_mono hK₀ hr0,image_mono hK₁ hr1⟩

end GeneralMultibrot.ActualALMeasuredSelection
