/-
Connectedness-free interfaces for the genuine consecutive physical
satellite-copy chain. The true connectedness of each actual narrow
survivor copy is supplied by Stage.connected (its own actual
parameter-cut construction), not as an additional hypothesis.
-/
module
public import GeneralMultibrot.ActualSatelliteStageConnected
public import GeneralMultibrot.ActualConsecutiveSatelliteChain
public import GeneralMultibrot.ActualNestedNarrowValueSurvivors

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualSatelliteCopyNestingStrong
open GeneralMultibrot.ActualConsecutiveSatelliteChain GeneralMultibrot.ActualConsecutiveParentComponentCopy
open GeneralMultibrot.ActualNestedNarrowValueSurvivors
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualNarrowCopyLocus
namespace GeneralMultibrot.ActualConsecutiveSatelliteChainFull
set_option maxHeartbeats 1000000

theorem actual_consecutive_satellite_copies_nested_full {d p q s:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(P:Stage hd E a p q)(C:Stage hd E a (p*q) s):
    C.copy⊆P.copy ∧ C.copy⊆P.wake ∧
      ∃ X:ℂ→ℂ,ContinuousOn X C.copy ∧
        cycleMultiplier d C.r (X C.r) (p*q)=cycleMultiplier d C.r C.rootPoint (p*q) ∧
        ∀ c∈C.copy,ExactPeriodicPoint d c (X c) (p*q)∧
          X c∈narrowPuzzle hd c (p*q) P.A P.B ∧
          (c≠C.r→C.A∈landingAngles d hd c (X c)∧C.B∈landingAngles d hd c (X c)):=
  actual_consecutive_satellite_copies_nested_strong hd E hE P C (C.connected hE)

theorem actual_consecutive_satellite_link_and_root_full {d p q s:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a w:ℂ}(P:Stage hd E a p q)(C:Stage hd E a (p*q) s)
    (hL:Link d (p*q) s w C.center)
    (hwr:C.r∈closure (connectedComponentIn (hyperbolicLocus d) w)):
    Link d (p*q) s P.center C.center∧
      C.r∈closure (connectedComponentIn (hyperbolicLocus d) P.center):=
  actual_consecutive_satellite_link_and_root hd E hE P C (C.connected hE) hL hwr


theorem actual_triple_satellite_anchor_in_older_value_survivors_full {d p q s t:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(P:Stage hd E a p q)(C:Stage hd E a (p*q) s)(D:Stage hd E a ((p*q)*s) t):
    D.copy⊆C.copy ∧ D.copy⊆C.wake ∧
      ∃ X:ℂ→ℂ,ContinuousOn X D.copy∧
        cycleMultiplier d D.r (X D.r) ((p*q)*s)=cycleMultiplier d D.r D.rootPoint ((p*q)*s)∧
        ∀ c∈D.copy,ExactPeriodicPoint d c (X c) ((p*q)*s)∧
          X c∈narrowPuzzle hd c ((p*q)*s) C.A C.B∧
          (∀ j:ℕ,((criticalIter d c)^[p*q])^[j] (X c)∈narrowPuzzle hd c (p*q) P.A P.B)∧
          (c≠D.r→D.A∈landingAngles d hd c (X c)∧D.B∈landingAngles d hd c (X c)):=
  actual_triple_satellite_anchor_in_older_value_survivors hd E hE P C D (C.connected hE) (D.connected hE)

end GeneralMultibrot.ActualConsecutiveSatelliteChainFull
