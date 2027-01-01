/- Actual fixed normalized-period escape budget. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualALRelativeEscapeAverage
public import GeneralMultibrot.ActualALRelativeFullCover
public import GeneralMultibrot.ActualALEscapingWalkBudget
public import GeneralMultibrot.ActualALEscapeTerminalLabels
public import GeneralMultibrot.ActualALCoherentInitialLift
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical unitInterval ENNReal Finset
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnRelativePaletteGeometry GeneralMultibrot.ActualALSewnRelativeThin
open GeneralMultibrot.ActualALRelativeAllTestTrim GeneralMultibrot.ActualALSewnRelativeTrim
open GeneralMultibrot.ActualALRelativeCoreMetrics GeneralMultibrot.ActualALFullTargetTrimRadial
open GeneralMultibrot.ActualALRelativeLowerEnvironment GeneralMultibrot.ActualALRelativeGapEndpoints
open GeneralMultibrot.ActualALSewnThinFiberBound
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily
open GeneralMultibrot.ActualALProperThinComponents GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily GeneralMultibrot.ActualALPositiveTrimGapTails
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualALRelativeLowerCount GeneralMultibrot.ActualALSewnFrameMeasure
open GeneralMultibrot.ActualALSewnThinFrameSurface GeneralMultibrot.ActualALSewnUpperFullTails
open GeneralMultibrot.ActualALSewnUpperOuterSafety GeneralMultibrot.ActualALSewnUpperMarkedEnds
open GeneralMultibrot.ActualALSewnUpperArch GeneralMultibrot.ActualALSewnUpperRim
open GeneralMultibrot.ActualALSewnUpperFrameLabels GeneralMultibrot.ActualALUpperProperSegments
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.ActualALSewnUpperSegmentFields GeneralMultibrot.ActualALSewnActualTinyPoint
open GeneralMultibrot.ActualALRelativeFrameEnvironment GeneralMultibrot.ActualALRelativeMeasuredFrame
open GeneralMultibrot.ActualALRelativeEscapeContactProvider GeneralMultibrot.ActualALRelativeLowerMeasured
open GeneralMultibrot.ActualALUpperDownProjection GeneralMultibrot.ActualALSewnLiteralUpperRep
open GeneralMultibrot.ActualALSewnUpperLiteralEnds GeneralMultibrot.ActualALSewnUpperFrameDownGeometry
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualALRetainedReadouts GeneralMultibrot.ActualALSewnFrameAtlas
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualALPartialLeafSmooth
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily MeasureTheory
open GeneralMultibrot.ActualALRelativeUpperGap GeneralMultibrot.ActualALSewnLocalPas
open GeneralMultibrot.ActualALSewnRetainedPassages GeneralMultibrot.ActualALSewnUpperOuterRetraction
open GeneralMultibrot.ActualALRawContactRead GeneralMultibrot.ActualALSewnLiteralBorel
open GeneralMultibrot.ActualALRetainedBorelRegistry GeneralMultibrot.ActualALIndexedPartialLift
open GeneralMultibrot.ActualPrimitiveTrivialGapCompression GeneralMultibrot.ActualPrimitiveFreeCompletedGap
open GeneralMultibrot.ActualPrimitiveRawContactPartition GeneralMultibrot.ActualFiniteContactWalk
open GeneralMultibrot.ActualFiniteIslandWalk GeneralMultibrot.ActualALCompactContactRegistry
open GeneralMultibrot.ActualALSewnOuterArch GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualALRelativeUpperWalkLeaves
open GeneralMultibrot.ActualALRelativeSkippedPassages
open GeneralMultibrot.ActualALRelativeRetainedPassages
open GeneralMultibrot.ActualALRelativeRouteSystem GeneralMultibrot.ActualALSewnClosedFromProper
open GeneralMultibrot.PrimitiveProperFromClosedHomotopy GeneralMultibrot.ActualALSewnTinyRingTails
open GeneralMultibrot.ActualALSewnActualTinyPoint
open GeneralMultibrot.ActualALRelativeRoutePas GeneralMultibrot.PrimitiveActualRimCoordinate
open GeneralMultibrot.PrimitiveRouteQuotient GeneralMultibrot.ActualALRelativeLowerBorel
open GeneralMultibrot.RoutePunct GeneralMultibrot.PrimitiveCoverIslandRank
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.ActualALRelativeRouteBorel GeneralMultibrot.ActualALRelativeDeckCount
open GeneralMultibrot.ActualALUpperSegmentAction GeneralMultibrot.PrimitiveRouteCrossingBridge
namespace GeneralMultibrot.ActualALRelativeEscapeAverage
open GeneralMultibrot.ActualALRelativeLowerMarks GeneralMultibrot.ActualALSewnLowerClassCount
open GeneralMultibrot.ActualALSewnLargeTailMarks GeneralMultibrot.ActualALSewnUpperCollarGeometry
open GeneralMultibrot.ActualALEnlargedCollarClamp GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
open GeneralMultibrot.ActualALSewnUpperFrameAtlas GeneralMultibrot.ActualPrimitiveThinSystem
open GeneralMultibrot.ActualPrimitiveEndCompactness GeneralMultibrot.PrimitiveCanonicalProperClass
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
variable {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
variable {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N level:ℕ}(A:PhysicalLagContext G V A₀ N)
variable {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A level T')
variable (s:ℕ)(U:RelativeFineTimeData A M (s*(towerPeriod 1 T'.relative (level+1))))
variable [NeZero (towerPeriod 1 T'.relative (level+1))]

open GeneralMultibrot.ActualALRelativeFullBase GeneralMultibrot.ActualALRelativeFullCover
open GeneralMultibrot.ActualALRelativeUpperMetric GeneralMultibrot.ActualALSewnLiteralBase
open GeneralMultibrot.ActualALEscapingWalkBudget GeneralMultibrot.ActualALIncompletePrefix
open GeneralMultibrot.ActualALRelativeLowerCount GeneralMultibrot.ActualALSewnFrameAtlas
open GeneralMultibrot.PrimitiveWalkLossFull GeneralMultibrot.ActualALRelativeEscapeContactProvider
open GeneralMultibrot.ActualALRelativeMeasuredFrame GeneralMultibrot.ActualALSewnFrameMeasure
open GeneralMultibrot.ActualALRelativeFrameEnvironment GeneralMultibrot.ActualALSewnPhysicalDiskFamily GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.ActualALRelativeAllTestTrim GeneralMultibrot.ActualALRelativeLowerMeasured
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualDLMaximalInitialLift GeneralMultibrot.FoliatedRectangleFlow
local notation "p₀"=>towerPeriod 1 T'.relative (level+1)
local notation "Aₙ"=>A.time.A (s*p₀)
local notation "A₀'"=>A.time.A 0
local notation "H"=>M.marked.B.S.S
variable (L:LowSystem (M.marked.B.S.S))
variable {w Wout:ℝ}(Ar:Arcs (towerPeriod 1 T'.relative (level+1)) 1 w Wout 53)
variable (arc:Ar.Arc→Arc M.marked.B.S.P M.marked.B.S.h)
variable (hneq:∀α β,α≠β→¬(arc α).Eqv (arc β))
variable (hWt:∀α,Ar.X α=(arc α).wid-2)
variable (hB0:∀α,(arc α).e=some (phase (Ar.asrc α)))
variable (hB1:∀α,(arc α).f=some (phase (Ar.atgt α)))
variable (hLw:∀i,Ar.lw i=1/(M.marked.B.S).h (some (phase i)))
variable (Rec₀:∀α,Rec (arc α))
variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{ι:ℂ→ℂ}
variable (Lift:∀i,MarkedInitialLift (X i) (q i) ι (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D)
variable (hInj:∀i,InjOn (q i) (Bx (X i)))
variable (hDis:∀i k,i≠k→Disjoint (q i '' Bx (X i)) (q k '' Bx (X k)))
variable {Bad:Set (Fin m×ℝ)}(hBad:MeasurableSet Bad)
variable (hMax:∀ell∈Bad,∃τ:ℝ,0<τ∧τ≤1∧fiber (Lift ell.1) ell.2=Ioo 0 τ∧
  ∀C:Set ℂ,IsCompact C→C⊆(A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D→∀ᶠ t:ℝ in 𝓝[<] τ,vertical (Lift ell.1) ell.2 t∉C)
variable (lower:Fin m→Fin (towerPeriod 1 T'.relative (level+1)))
local notation "loCap"=>fun i:Fin m=>GeneralMultibrot.ActualFilledEndData.FilledEnd.H Aₙ '' actualFlower M.packet.Child.L (M.packet.r (lower i))
variable (hLow:∀ell∈Bad,∀O∈𝓝ˢ ((fun i:Fin m=>(A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).H '' actualFlower M.packet.Child.L (M.packet.r (lower i))) ell.1),∀ᶠ t:ℝ in 𝓝[>] 0,
  linePt ell.2 t∈(Lift ell.1).Good∧vertical (Lift ell.1) ell.2 t∈O)


include U L hneq hWt hB0 hB1 hLw Rec₀ hInj hDis hBad hMax hLow in
/-- Evaluate the actual physical Base/Cover at the fixed relative
period and fixed width. Do not generalize its scalar hypothesis
to periods below the already selected lag threshold. -/
theorem actual_relative_large_escape_fixed_p {K ε:ℝ}
    (hw:w=2*K)
    (hBudget:∀B:Base p₀ s (d^s) 1 (2*K) Wout 53,∀V:Cover B (fun D v e=>actualTraceClassBound D s v e),
      (∀ell,B.sTgt (B.seg ell (B.slen ell-1))=none)→B.μ.real univ≤ε*(p₀:ℝ)*K):
    (lm X).real Bad≤ε*(p₀:ℝ)*K:=by
  obtain ⟨B,V,hMass,hEsc⟩:=actual_relative_escape_base_cover A M s U L Ar arc hneq hWt hB0 hB1 hLw Rec₀ Lift hInj hDis hBad hMax lower hLow (Dmax:=d^s) le_rfl
  subst w
  unfold Measure.real
  rw[←hMass]
  exact hBudget B V hEsc

end GeneralMultibrot.ActualALRelativeEscapeAverage
