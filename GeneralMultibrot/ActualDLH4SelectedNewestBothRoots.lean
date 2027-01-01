/- The actual selected H4 star is the newest satellite orbit, not
an arbitrary OUTER marked star. Its two distinct incident host
phases share the same physical latest divider. This follows
from exact full-return ray period on the actual chosen CellSystem,
using the already proved all-incident theorem. No new masking,
mass restriction, or replacement of the original selected class. -/
module
public import GeneralMultibrot.ActualALActualTwoDepthSelection
public import GeneralMultibrot.ActualALGlobalOuterRoute
public import GeneralMultibrot.ActualALOldStarHostCapacity
public import GeneralMultibrot.ActualALLagS5FixedLabelExclusion
@[expose] public section
open Set Function Filter Topology Complex unitInterval MeasureTheory
open scoped ENNReal BigOperators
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
open GeneralMultibrot.ActualPhaseAStarVisits GeneralMultibrot.ActualPhaseAOrbitCellIncidence
open GeneralMultibrot.ActualOuterCellSeparators GeneralMultibrot.ActualALFirstOtherStarGap
open GeneralMultibrot.ActualALPrimaryAuxiliaryTestAssembly GeneralMultibrot.ActualALStarWeightCapacity
open GeneralMultibrot.ActualALMeasuredStarSelection GeneralMultibrot.ActualALFullMeasuredLiftFlow
open GeneralMultibrot.ActualALIncidentAuxiliaryMetric
open GeneralMultibrot.ActualPhaseAStarDiskSetup GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualALStarSelectionScalar GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.FoliatedRectangleFlow.Flow
open GeneralMultibrot.ActualALFixedLagCornerCut GeneralMultibrot.ActualALBoundedLagLightBudget
open GeneralMultibrot.CanonicalActualALHorizontalMass GeneralMultibrot.ActualALSelectionLossConstants

noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)(B:ActualCoarseAtlas A M P Z)
    (U:RelativeFineTimeData A M 1)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (hp:3≤towerPeriod 1 T'.relative (i+1))
    {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
local notation "p₀"=>towerPeriod 1 T'.relative (i+1)
local notation "K_b"=>relativeCoarsePhysical A M
local notation "St"=>(GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))
local notation "g"=>criticalIter d A.support.a
variable [NeZero (towerPeriod 1 T'.relative (i+1))]
variable (Q₂:HorizontalInitialData (A.time.A l) (A.time.A 0)
  (A.time.incAt 0 l (Nat.zero_le _)) (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
  (R:∀w:Fin (l+1),AllTimePieceReturn A M l w.val)
  (H1:MeasuredActualH1Family A M P Z B U C₁ hp D Q₂.Lift R)

theorem actual_H4_selected_newest_both_roots
    {x:↥(M.Z i).X}(hx:x∈modelInnerCenters A M)
    {k:Fin m}(Ref:ActualNeighbourReference A M P Z B U C₁ hp D Q₂ R H1 x k):
    x.val=g^[Ref.ref.D.arc.e.val] (St).y∧x.val=g^[Ref.ref.D.arc.f.val] (St).y:=by
  have hx':x.val∈range (fun k:Fin (towerPeriod 1 T'.relative i)=>g^[k.val] (M.Z i).y):=by
    obtain ⟨k,_,hk⟩:=Finset.mem_image.1 hx
    exact ⟨k,congrArg Subtype.val hk⟩
  obtain ⟨u,hu⟩:=actual_AL_newest_star_inner_index A M x hx'
  obtain ⟨v,hv⟩:=Ref.ref.host0
  obtain ⟨w,hw⟩:=Ref.ref.host1
  have hn:x.val∈frontier (cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((St).sample Ref.ref.D.arc.e)):=by
    rw [←congrArg Subtype.val Ref.star,←hv]
    exact ((H1.C Ref.ref.D.arc.e).b v).2.2
  have hf:x.val∈frontier (cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((St).sample Ref.ref.D.arc.f)):=by
    rw [←congrArg Subtype.val Ref.star,←hw]
    exact ((H1.C Ref.ref.D.arc.f).b w).2.2
  exact ⟨actual_AL_inner_star_all_incident St A.support.ha u Ref.ref.D.arc.e hu ⟨x.property,hn⟩,
    actual_AL_inner_star_all_incident St A.support.ha u Ref.ref.D.arc.f hu ⟨x.property,hf⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
