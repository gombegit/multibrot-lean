/-  Exact global canonical profile of the ACTUAL selected model
physical tower. The shifted normalized marked system is reindexed
only along proved equality of stage periods/relative periods and
literal critical-zero fills. No new marked end is chosen. The old
filled end can then be sewn while retaining its exact same height,
projection and exterior normalization. -/
module
public import GeneralMultibrot.ActualB13BoundedALOriginWithModelPhysicalTowers
public import GeneralMultibrot.ActualB13ShiftedMarkedGRProfile
public import GeneralMultibrot.ActualDLRelativeSelectedEarlier
public import GeneralMultibrot.ActualFilledEndFromMarked
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.ActualGRStageSemicontinuity (stageZeroSurvivor)
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000

theorem actual_stage_survivor_of_typed_HEq {d p p' q q':ℕ}{hd:2≤d}{E:ExteriorData d}{a c:ℂ}
    (hp:p=p')(hq:q=q')(F:Stage hd E a p q)(G:Stage hd E a p' q')(h:HEq F G):
    stageZeroSurvivor F c=stageZeroSurvivor G c:=by
  subst p'
  subst q'
  rw[eq_of_heq h]

theorem actual_flower_of_equal_return_fills {d p p' q q':ℕ}{c:ℂ}(hp:p=p')(hq:q=q')
    (F:LittleReturn d c (p*q))(G:LittleReturn d c (p'*q'))(h:littleFill F=littleFill G)(k:Fin p):
    actualFlower F k=actualFlower G (Fin.cast hp k):=by
  subst p'
  subst q'
  simp[actualFlower,h]

theorem actual_reindex_marked_system_same_heights {p p':ℕ}{V:Set ℂ}{K:Fin p→Set ℂ}{L:Fin p'→Set ℂ}
    (hp:p=p')(hK:∀k,K k=L (Fin.cast hp k))(M:MarkedSystem V K):
    ∃N:MarkedSystem V L,
      (∀k,N.h (some (Fin.cast hp k))=M.h (some k))∧N.h none=M.h none:=by
  subst p'
  have hFun:K=L:=funext (fun k=>by simpa using hK k)
  subst L
  exact ⟨M,fun _=>rfl,rfl⟩

theorem actual_model_physical_global_marked_profile {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (U:BoundedTower hd E c b)(T:PhysicalTower d hd E c c 1)
    (hq:T.q=U.relative)(hStage:∀n,HEq (T.stage n).S (U.S n))
    (S:∀n,ControlledStage U n)(M:∀n,ShiftedModelMarkedSystem S n)
    (n:ℕ)(G:StageCyclicData T n):
    let hp:towerPeriod 1 U.relative (n+1)=towerPeriod 1 T.q (n+1):=congrArg (fun f=>towerPeriod 1 f (n+1)) hq.symm
    ∃N:MarkedSystem {z:ℂ|greenPotential d c z<1} (actualFlower G.R.L),
      (∀k,N.h (some (Fin.cast hp k))=(M n).h (some k))∧N.h none=(M n).h none∧
      N.h (some G.center)= (actualShiftedModelWidth M n)⁻¹:=by
  intro hp
  have hq':U.relative (n+1)=T.q (n+1):=congrFun hq.symm _
  have hPer:towerPeriod 1 T.q (n+1)=U.period (n+1):=hp.symm.trans (actual_GR_period_equals_model_period U (n+1)).symm
  have hSurv:sourceZero T (n+1)=U.zero (n+1):=
    actual_stage_survivor_of_typed_HEq hPer hq'.symm (T.stage (n+1)).S (U.S (n+1)) (hStage (n+1))
  have hFill:littleFill (S (n+1)).P.L=littleFill G.R.L:=by rw[(S (n+1)).fill,G.fill,hSurv]
  have hK(k:Fin (towerPeriod 1 U.relative (n+1))):
      actualFlower (S (n+1)).P.L k=actualFlower G.R.L (Fin.cast hp k):=
    actual_flower_of_equal_return_fills hp hq' (S (n+1)).P.L G.R.L hFill k
  obtain ⟨N,hN,hOuter⟩:=actual_reindex_marked_system_same_heights hp hK (M n)
  let k:=actualShiftedModelCentralIndex U n
  have he:Fin.cast hp k=G.center:=Fin.ext (by
    have hCenter:=G.centerLast
    change towerPeriod 1 U.relative (n+1)-1=G.center.val
    omega)
  exact ⟨N,hN,hOuter,by rw[←he,hN];simp[actualShiftedModelWidth,k]⟩

theorem actual_old_physical_filled_end_from_same_global_mark {d:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e 1}{n:ℕ}(G:StageCyclicData T n)
    (hc:c∈RepellingInfinite d)
    (N:MarkedSystem {z:ℂ|greenPotential d c z<1} (actualFlower G.R.L)):
    ∃A₀:FilledEnd (G.Y {z:ℂ|greenPotential d c z<1} 0) (G.K 0),
      A₀.φ=N.φ G.center∧A₀.θ=N.θ G.center∧A₀.P=N.P (some G.center)∧
      A₀.h=N.h (some G.center):=by
  let V:Set ℂ:={z|greenPotential d c z<1}
  let K:=actualFlower G.R.L
  have hY:G.Y V 0=physicalDomain V K:=by simp[V,K,StageCyclicData.Y,depthDomain,physicalDomain]
  have hB:G.K 0=K G.center:=G.baseCap
  have hVo:IsOpen V:=(actual_green_sublevel_properties hd hc.1 (show (0:ℝ)<1 by norm_num)).1
  have hYo:IsOpen (G.Y V 0):=by rw[hY];exact hVo.sdiff (isCompact_iUnion G.compact).isClosed
  have hYB:G.Y V 0⊆(G.K 0)ᶜ:=by
    rw[hY,hB]
    exact fun z hz he=>hz.2 (mem_iUnion.2 ⟨G.center,he⟩)
  have hE:ExteriorPair (G.K 0) (N.φ G.center) (N.θ G.center):=by rw[hB];exact N.ext _
  have hU:UniversalEnd (G.Y V 0) (𝓝ˢ (G.K 0)) (N.θ G.center) (N.P (some G.center)) (N.h (some G.center)):=by
    rw[hY,hB];exact N.Uend _
  exact actual_filled_end_from_marked (hB.symm ▸ G.compact G.center) (hB.symm ▸ G.conn G.center)
    (hB.symm ▸ (G.nontrivial G.center).nonempty) hYo hYB hE hU

end GeneralMultibrot.ActualNormalizedFilledEnd
