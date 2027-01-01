/-  At any sufficiently large actual width record, build the same
physical lagged context, normalized relative marked system and the
complete selected two-depth AL family. The chosen old and previous
actual marked widths come from the one fixed original profile.
No local width or good-family assumption remains in this selector.
The retained DL/H4 registry is still a separate geometric theorem. -/
module
public import GeneralMultibrot.ActualB13CoherentRecordPhysicalProfiles
public import GeneralMultibrot.ActualB13LiteralLagCompleteRecordSelector
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.ActualALBoundedLagLightBudget
open GeneralMultibrot.ActualALNoncircularConstants GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4700000

structure ActualFixedLagSelectedRecord {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    (X:ActualRecordPhysicalProfile T M)(j i:ℕ){δ:ℝ}(Par:Parameters d b δ) where
  A:PhysicalLagContext (X.G j) {z:ℂ|greenPotential d c z<1} (X.lag j) 0
  T':BoundedTower hd E A.support.a b
  Rel:RelativeLagModel A i T'
  hp:3≤towerPeriod 1 T'.relative (i+1)
  P:RelativePhysicalMarkGeometry A Rel
  Z:CoarseMarkAtlas A Rel P
  B:ActualCoarseAtlas A Rel P Z
  U₁:RelativeFineTimeData A Rel 1
  C₁:ArbitraryTimeFineMarkAtlas A Rel P 1 U₁
  selection:letI:NeZero (towerPeriod 1 T'.relative (i+1)):=⟨by omega⟩
    ActualALRecordSelection A Rel P Z B U₁ C₁ hp Par (actualShiftedModelWidth M (j+i+1))

theorem actual_fixed_lag_selected_record {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    (X:ActualRecordPhysicalProfile T M)(hED:∀z,E.chart z=parameterPhi d hd z)
    (hc:c∈RepellingInfinite d)(hb:∀k,T.q k≤b)
    (j i:ℕ){δ:ℝ}(Par:Parameters d b δ)(hδ:0<δ)(hδ':δ<1/8)(hLag:i+1=Par.lag)
    (hMax:∀v≤j+i+1,actualShiftedModelWidth M v≤actualShiftedModelWidth M (j+i+1))
    (hK:0<actualShiftedModelWidth M (j+i+1))
    (hKC:4*Par.C/Par.ε≤actualShiftedModelWidth M (j+i+1))
    (hLarge:424*(d:ℝ)≤actualShiftedModelWidth M (j+i+1))
    (hLight:additiveLight Par≤Par.ε*actualShiftedModelWidth M (j+i+1))
    (hCorner₀:additiveCorner Par≤Par.ε*actualShiftedModelWidth M (j+i+1))
    (hCorner₁:additiveCorner Par≤Par.«λ»*wideFraction d*actualShiftedModelWidth M (j+i+1))
    (hBig:6/δ≤wideFraction d*actualShiftedModelWidth M (j+i+1)/(2*(b:ℝ)^2))
    (hBudget:∀s≤Par.S,∀(p:ℕ)[NeZero p],∀K Wout:ℝ,
      Par.lag≤p→0<K→Wout≤K→4*Par.C/Par.ε≤K→
      ∀B:Base p s (d^s) 1 (2*K) Wout 53,
      ∀C:Cover B (fun D v e=>actualTraceClassBound D s v e),
        (∀ell,B.sTgt (B.seg ell (B.slen ell-1))=none)→B.μ.real univ≤Par.ε*(p:ℝ)*K):
    Nonempty (ActualFixedLagSelectedRecord X j i Par):=by
  classical
  let V:Set ℂ:={z|greenPotential d c z<1}
  obtain ⟨hVo,hVs,hVb⟩:=actual_green_sublevel_properties hd hc.1 (show (0:ℝ)<1 by norm_num)
  have hLV:sourceZero T j⊆V:=by
    intro z hz
    have hp:0<towerPeriod 1 T.q (j+1):=(X.G j).per.1
    have hz':z∈littleFill (X.tracked j).L:=(X.trackFill j).symm ▸ hz
    have hF:z∈filledJuliaSet d c:=littleCycle_subset_filled hp (X.tracked j).L
      (mem_littleCycle.2 ⟨0,hp,z,hz',by simp⟩)
    change greenPotential d c z<1
    rw[greenPotential_zero_of_mem_filled hd hF]
    norm_num
  obtain ⟨A⟩:=actual_AL_physical_lag_context (X.G j) hED hc (X.tracked j) (X.trackFill j)
    (show (0:ℝ)<1 by norm_num) hLV (X.lag j) 0
  obtain ⟨T',hRel⟩:=
    actual_AL_relative_lag_model (i:=i) A hED hc hb
  let M':=Classical.choice hRel
  -- The fixed lag is already ≥8*d; hence at least two relative
  -- stages occur. No period-two selected system enters AL selection.
  have hi:2 ≤ i+1:=by have:=Par.lagBig;omega
  have hPow:4≤2^(i+1):=by
    obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hi
    rw[hk,pow_add]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide:0<2))
  have hp:3≤towerPeriod 1 T'.relative (i+1):=(show 3≤4 by decide).trans
    (hPow.trans (actual_bounded_lag_period b T'.relative T'.bound (i+1)).1)
  have hKV:∀k,actualFlower (X.G j).R.L k⊆V:=by
    intro k z hz
    change greenPotential d c z<1
    rw[greenPotential_zero_of_mem_filled hd ((X.G j).global k hz)]
    norm_num
  have hGlob:∀k,actualShiftedModelWidth M (j+i+1)/(d:ℝ)≤((X.Global (j+i+1)).h (some k))⁻¹∧
      ((X.Global (j+i+1)).h (some k))⁻¹≤actualShiftedModelWidth M (j+i+1):=
    fun k=>⟨X.lower _ (by omega) k,X.upper _ k⟩
  have hOld:(X.lag j).h⁻¹≤actualShiftedModelWidth M (j+i+1):=by
    rw[X.lagH,X.center,inv_inv]
    exact hMax j (by omega)
  obtain ⟨P,Z,B,U₁,C₁,⟨rec⟩⟩:=
    actual_literal_lag_complete_record_selector A M' hED hc hb hVo hVs hVb hKV
      (X.G (j+i+1)) (X.Global (j+i+1)) hp Par hδ hδ' hLag hK hKC hLarge hGlob hOld
      hLight hCorner₀ hCorner₁ hBig hBudget
  exact ⟨⟨A,T',M',hp,P,Z,B,U₁,C₁,rec⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
