/-  One actual original marked physical profile at every record
index of the SAME chosen model width family. The previous and
lagged filled ends retain precisely the original heights/charts. -/
module
public import GeneralMultibrot.ActualB13ModelPhysicalStageMarkedProfile
public import GeneralMultibrot.ActualB13ControlledStageTrackedReturns
public import GeneralMultibrot.ActualB13RelativeStageExactModelOldMarks
public import GeneralMultibrot.ActualB13ShiftedRecordLowerScales
public import GeneralMultibrot.ActualB13ShiftedRecordUpperScales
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
open GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3900000

structure ActualRecordPhysicalProfile {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}(T:PhysicalTower d hd E c c 1)
    {S:∀n,ControlledStage U n}(M:∀n,ShiftedModelMarkedSystem S n) where
  G:∀n,StageCyclicData T n
  Global:∀n,MarkedSystem {z:ℂ|greenPotential d c z<1} (actualFlower (G n).R.L)
  center:∀n,(Global n).h (some (G n).center)=(actualShiftedModelWidth M n)⁻¹
  lower:∀n,0<n→∀k,actualShiftedModelWidth M n/(d:ℝ)≤((Global n).h (some k))⁻¹
  upper:∀n k,((Global n).h (some k))⁻¹≤actualShiftedModelWidth M n
  outer:∀n,((Global n).h none)⁻¹≤4*Real.pi
  marked:∀n i,FilledEnd (flowerComplement (G n).R.L 1) (actualFlower (G n).R.L i)
  sameMark:∀n i,(marked n i).h=(Global n).h (some i)
  lag:∀n,FilledEnd ((G n).Y {z:ℂ|greenPotential d c z<1} 0) ((G n).K 0)
  lagH:∀n,(lag n).h=(Global n).h (some (G n).center)
  tracked:∀n,TrackedReturn d hd c (towerPeriod 1 T.q (n+1))
  trackFill:∀n,littleFill (tracked n).L=sourceZero T n

theorem actual_coherent_record_physical_profile {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (U:BoundedTower hd E c b)(hE:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)
    (T:PhysicalTower d hd E c c 1)(hq:T.q=U.relative)(hStage:∀n,HEq (T.stage n).S (U.S n))
    (S:∀n,ControlledStage U n)(A:∀n,CellStateAt S 1 n)
    (hNext:∀n,(A (n+1)).X=(A n).X∪range
      (fun i:Fin (towerPeriod 1 U.relative (n+1))=>(criticalIter d c)^[i.val] (A (n+1)).y))
    (M:∀n,ShiftedModelMarkedSystem S n):
    Nonempty (ActualRecordPhysicalProfile T M):=by
  classical
  let G:=fun n=>Classical.choice (actual_AL_stage_cyclic_data T hE hc n)
  let hp(n:ℕ):towerPeriod 1 U.relative (n+1)=towerPeriod 1 T.q (n+1):=congrArg (fun f=>towerPeriod 1 f (n+1)) hq.symm
  choose N hN using fun n=>actual_model_physical_global_marked_profile U T hq hStage S M n (G n)
  have hLo(n:ℕ)(hn:0<n)(k:Fin (towerPeriod 1 T.q (n+1))):
      actualShiftedModelWidth M n/(d:ℝ)≤((N n).h (some k))⁻¹:=by
    let r:=Fin.cast (hp n).symm k
    have he:Fin.cast (hp n) r=k:=by simp[r]
    rw[←he,(hN n).1]
    exact actual_shifted_record_global_lower_scales U hE hc S A hNext M n hn r
  have hUp(n:ℕ)(k:Fin (towerPeriod 1 T.q (n+1))):((N n).h (some k))⁻¹≤actualShiftedModelWidth M n:=by
    let r:=Fin.cast (hp n).symm k
    have he:Fin.cast (hp n) r=k:=by simp[r]
    rw[←he,(hN n).1]
    exact (actual_shifted_record_upper_scales U hE hc S A hNext M n).1 r
  have hOut(n:ℕ):((N n).h none)⁻¹≤4*Real.pi:=by
    rw[(hN n).2.1]
    exact (actual_shifted_record_upper_scales U hE hc S A hNext M n).2
  let V:Set ℂ:={z|greenPotential d c z<1}
  obtain ⟨hVo,_,_⟩:=actual_green_sublevel_properties hd hc.1 (show (0:ℝ)<1 by norm_num)
  have hEnd(n:ℕ)(i:Fin (towerPeriod 1 T.q (n+1))):
      ∃F:FilledEnd (flowerComplement (G n).R.L 1) (actualFlower (G n).R.L i),
        F.h=(N n).h (some i):=by
    have hY:flowerComplement (G n).R.L 1=physicalDomain V (actualFlower (G n).R.L):=by
      unfold flowerComplement physicalDomain
      ext z
      simp[V,outer,not_le]
    have hYo:IsOpen (flowerComplement (G n).R.L 1):=by
      rw[hY]
      exact hVo.sdiff (isCompact_iUnion (G n).compact).isClosed
    have hYK:flowerComplement (G n).R.L 1⊆(actualFlower (G n).R.L i)ᶜ:=by
      rw[hY]
      exact fun z hz h=>hz.2 (mem_iUnion.2 ⟨i,h⟩)
    have hU:UniversalEnd (flowerComplement (G n).R.L 1) (𝓝ˢ (actualFlower (G n).R.L i))
        ((N n).θ i) ((N n).P (some i)) ((N n).h (some i)):=by
      rw[hY];exact (N n).Uend i
    obtain ⟨F,_,_,_,hF⟩:=actual_filled_end_from_marked ((G n).compact i) ((G n).conn i)
      ((G n).nontrivial i).nonempty hYo hYK ((N n).ext i) hU
    exact ⟨F,hF⟩
  choose Mark hMark using hEnd
  choose Lag hLag using fun n=>actual_old_physical_filled_end_from_same_global_mark (G n) hc (N n)
  let Tr(n:ℕ):TrackedReturn d hd c (towerPeriod 1 T.q (n+1)):=
    hp n ▸ actualControlledStageTrackedReturn U hE hc S n
  have hTrack(n:ℕ):littleFill (Tr n).L=sourceZero T n:=by
    dsimp[Tr]
    rw[actual_tracked_return_little_fill_period_cast]
    change littleFill (S n).P.L=sourceZero T n
    rw[(S n).fill]
    have hq':T.q n=U.relative n:=congrFun hq n
    have hPer:towerPeriod 1 T.q n=U.period n:=by
      rw[hq,←actual_GR_period_equals_model_period U n]
    exact (actual_stage_survivor_of_typed_HEq hPer hq' (T.stage n).S (U.S n) (hStage n)).symm
  exact ⟨⟨G,N,fun n=>(hN n).2.2,hLo,hUp,hOut,Mark,hMark,Lag,
    fun n=>(hLag n).2.2.2,Tr,hTrack⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
