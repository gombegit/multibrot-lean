/-  The SAME controlled stage return is a tracked return at every
stage. Prove the marked-contact invariant inductively using the
literal old/new fills, the actual zero divider and its full return
ray, rather than selecting a new physical compact or chart. -/
module
public import GeneralMultibrot.ActualALBoundedModelCellTower
public import GeneralMultibrot.ActualInitialSatelliteSurvivorData
public import GeneralMultibrot.ActualPairedSatelliteState
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALBoundedModelCellTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualSatelliteMarkedIntersections
open GeneralMultibrot.ActualInitialSatelliteSurvivorData
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

theorem actual_controlled_stage_tracked_marks {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀z,E.chart z=GeneralMultibrot.ActualDynamicalBoettcher.parameterPhi d hd z)
    (hc:c∈RepellingInfinite d)(S:∀n,ControlledStage T n):
    ∀n,markedIntersectionInvariant hd c (towerPeriod 1 T.relative (n+1)) (littleFill (S n).P.L):=by
  intro n
  induction n with
  | zero=>
    have hq:2≤T.relative 0:=(T.bound 0).1
    obtain ⟨hInv,hMod,hMarked⟩:=actual_global_initial_marked_parent hd c
    have hPos:0<towerPeriod 1 T.relative (0+1):=by
      change 0<1*T.relative 0
      omega
    have hSub:littleFill (S 0).P.L⊆filledJuliaSet d c:=by
      intro z hz
      exact littleCycle_subset_filled hPos (S 0).P.L (mem_littleCycle.2 ⟨0,hPos,z,hz,by simp⟩)
    exact actual_satellite_marked_intersections (p:=1) hd hq hc.1 (S 0).divPer
      (hc.2.1 _ 1 (S 0).divPer.periodic) subset_rfl hInv hMod hMarked (S 0).P.L
      (S 0).P.component (S 0).P.connected (S 0).P.bounded (S 0).P.full (S 0).P.skip
      (S 0).P.zero (S 0).divMem hSub (S 0).A_mem (S 0).fixed (S 0).minimal
  | succ n ih=>
    let p:=towerPeriod 1 T.relative (n+1)
    let q:=T.relative (n+1)
    have hq:2≤q:=(T.bound (n+1)).1
    have hSub:littleFill (S (n+1)).P.L⊆littleFill (S n).P.L:=by
      rw[(S (n+1)).fill,(S n).fill]
      exact T.zero_nested hE (Nat.le_succ n)
    exact actual_nested_satellite_marked_intersections hd hq hc.1 (S (n+1)).divPer
      (hc.2.1 _ p (S (n+1)).divPer.periodic) (S n).P.L (S n).P.component
      (S n).P.connected (S n).P.bounded (S n).P.zero ih
      (S (n+1)).P.L (S (n+1)).P.component (S (n+1)).P.connected
      (S (n+1)).P.bounded (S (n+1)).P.full (S (n+1)).P.skip (S (n+1)).P.zero
      (S (n+1)).divMem hSub (S (n+1)).A_mem (S (n+1)).fixed (S (n+1)).minimal

def actualControlledStageTrackedReturn {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀z,E.chart z=GeneralMultibrot.ActualDynamicalBoettcher.parameterPhi d hd z)
    (hc:c∈RepellingInfinite d)(S:∀n,ControlledStage T n)(n:ℕ):
    TrackedReturn d hd c (towerPeriod 1 T.relative (n+1)):=
  ⟨(S n).P.L,(S n).P.component,(S n).P.connected,(S n).P.bounded,(S n).P.full,
    (S n).P.skip,(S n).P.zero,actual_controlled_stage_tracked_marks T hE hc S n⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
