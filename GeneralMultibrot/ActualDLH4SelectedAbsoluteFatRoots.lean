/- The actual selected H4 absolute fat context has its literal physical divider, not
an arbitrary OUTER marked star. Its two distinct incident host
phases share the same physical latest divider. This follows
from exact full-return ray period on the actual chosen CellSystem,
using the already proved all-incident theorem. No new masking,
mass restriction, or replacement of the original selected class. -/
module
public import GeneralMultibrot.ActualDLH4SelectedNewestBothRoots
public import GeneralMultibrot.ActualDLH4RelativeRootAbsoluteFat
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
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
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

theorem actual_H4_selected_absolute_fat_roots
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)
    (Gp:StageCyclicData T (j+i))(Gn:StageCyclicData T (j+i+1))
    (F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    {x:↥(M.Z i).X}(hx:x∈modelInnerCenters A M)
    {k:Fin m}(Ref:ActualNeighbourReference A M P Z B U C₁ hp D Q₂ R H1 x k)
    (k₀ k₁:Fin (towerPeriod base T.q (j+i+2)))
    (hk₀:k₀.val=(M.packet.r Ref.ref.D.arc.e).val)
    (hk₁:k₁.val=(M.packet.r Ref.ref.D.arc.f).val):
    A.support.J.symm x.val=(F.C k₀).H.symm F.β∧
      A.support.J.symm x.val=(F.C k₁).H.symm F.β:=by
  obtain ⟨h₀,h₁⟩:=actual_H4_selected_newest_both_roots A M P Z B U C₁ hp D Q₂ R H1 hx Ref
  exact ⟨actual_H4_relative_root_absolute_fat A M hE hc Gp Gn F hx Ref.ref.D.arc.e h₀ k₀ hk₀,
    actual_H4_relative_root_absolute_fat A M hE hc Gp Gn F hx Ref.ref.D.arc.f h₁ k₁ hk₁⟩

end GeneralMultibrot.ActualALMeasuredSelection
