/- Exact degree of the AL-selected relative fine end in the
chosen physical sewn return. A true regular marked target
boundary point and complete cap-fiber census identify the local
degree of the ALREADY chosen MarkedCoverIso U.L l. No whole-
return d^(s*p) factor enters the selected local degree. Fresh
source reconstruction: not yet kernel checked. -/
module
public import GeneralMultibrot.ActualALRelativePartialLocalMarkedDegree
public import GeneralMultibrot.ActualALRelativeAllFineDegree
public import GeneralMultibrot.ActualALRelativeFineMarks
public import GeneralMultibrot.ActualALRelativeLagFineTime
public import GeneralMultibrot.ActualPhaseAFineLocalPeripheral
public import GeneralMultibrot.ActualPeripheralReturnChain
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualDLFilledPrunedTreeCover
open GeneralMultibrot.ActualFineReturnPeripheralDegree GeneralMultibrot.ActualPhaseAFineLocalPeripheral
open GeneralMultibrot.ActualPeripheralReturnChain GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.RepellingAccessibility GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)
    (s:ℕ)
variable (U:RelativeFineTimeData A M (s * towerPeriod 1 T'.relative (i+1)))

include P in
theorem actual_AL_relative_local_marked_degree (hc:c∈RepellingInfinite d)(l:Fin U.P.m):
    (U.L l).e.toNat≤d^s :=
  actual_AL_relative_partial_local_marked_degree A M P s _ U le_rfl hc l

end GeneralMultibrot.ActualALMeasuredSelection
