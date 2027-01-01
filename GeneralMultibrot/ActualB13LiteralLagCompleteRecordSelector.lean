/-  The complete AL selector on the literal same lagged marked system.
All local width hypotheses are derived by the true filled-end
comparison, not by comparing hybrid charts. The old central filled
end retains its original exact global height. -/
module
public import GeneralMultibrot.ActualB13ExactLagPacketWidthTransport
public import GeneralMultibrot.ActualB13RecordAbsoluteCutoff
public import GeneralMultibrot.ActualALCompleteRecordSelection
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualALNoncircularConstants GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3900000

theorem actual_literal_lag_complete_record_selector
    {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}
    {V:Set ℂ}{A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}
    (A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (hED:∀w,E.chart w=parameterPhi d hd w)(hc:c∈RepellingInfinite d)
    (hb:∀k,T.q k≤b)
    (hVo:IsOpen V)(hVs:IsSimplyConnected V)(hVb:IsBounded V)
    (hKV:∀k,actualFlower G.R.L k⊆V)
    (F:StageCyclicData T (j+i+1))
    (Global:MarkedSystem V (actualFlower F.R.L))
    (hp:3≤towerPeriod 1 T'.relative (i+1))
    {δ K:ℝ}(Par:Parameters d b δ)(hδ:0<δ)(hδ':δ<1/8)
    (hLag:i+1=Par.lag)
    (hK:0<K)(hKC:4*Par.C/Par.ε≤K)(hLarge:424*(d:ℝ)≤K)
    (hGlobal:∀k,K/(d:ℝ)≤(Global.h (some k))⁻¹∧(Global.h (some k))⁻¹≤K)
    (hOld:A₀.h⁻¹≤K)
    (hLight:additiveLight Par≤Par.ε*K)
    (hCorner₀:additiveCorner Par≤Par.ε*K)
    (hCorner₁:additiveCorner Par≤Par.«λ»*wideFraction d*K)
    (hBig:6/δ≤wideFraction d*K/(2*(b:ℝ)^2))
    (hBudget:∀s≤Par.S,∀(p:ℕ)[NeZero p],∀K Wout:ℝ,
      Par.lag≤p→0<K→Wout≤K→4*Par.C/Par.ε≤K→
      ∀B:Base p s (d^s) 1 (2*K) Wout 53,
      ∀C:Cover B (fun D v e=>actualTraceClassBound D s v e),
        (∀ell,B.sTgt (B.seg ell (B.slen ell-1))=none)→B.μ.real univ≤Par.ε*(p:ℝ)*K):
    letI:NeZero (towerPeriod 1 T'.relative (i+1)):=⟨by omega⟩
    ∃(P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)
      (B:ActualCoarseAtlas A M P Z)(U:RelativeFineTimeData A M 1)
      (C₁:ArbitraryTimeFineMarkAtlas A M P 1 U),
      Nonempty (ActualALRecordSelection A M P Z B U C₁ hp Par K):=by
  classical
  letI:NeZero (towerPeriod 1 T'.relative (i+1)):=⟨by omega⟩
  obtain ⟨r,hr,hLow,hUp,hOut⟩:=actual_exact_relative_lag_packet_widths A M hED hVo hVs hVb hKV F Global
  have hOld':(A.time.A 0).h⁻¹≤K:=by rw[A.time.baseEq];exact hOld
  have hInner(k:Fin (towerPeriod 1 T'.relative (i+1))):K/(d:ℝ)≤1/M.marked.B.S.h (some k):=by
    simpa only[one_div] using (hGlobal (r k)).1.trans (hLow k)
  have hOuter:1/M.marked.B.S.h none≤K:=by simpa only[one_div] using hOut.trans hOld'
  have hScale(k:Fin (towerPeriod 1 T'.relative (i+1))):1/M.marked.B.S.h (some k)≤2*K:=by
    rw[one_div]
    linarith [(hGlobal (r k)).2,hUp k,hOld']
  obtain ⟨P⟩:=actual_AL_relative_physical_mark_geometry A M hED hc
  obtain ⟨Z⟩:=actual_AL_relative_coarse_mark_atlas A M P hc hVb
  obtain ⟨B⟩:=actual_AL_coherent_coarse_atlas A M P Z hc
  obtain ⟨U⟩:=actual_AL_relative_lag_fine_time A M 1
  obtain ⟨C₁⟩:=actual_AL_arbitrary_time_fine_mark_atlas A M P 1 U hc hVb
  exact ⟨P,Z,B,U,C₁,
    actual_AL_complete_record_selection A M P Z B U C₁ hp Par hED hc hb hVb
      hδ hδ' hLag hK hKC hLarge hInner hOuter hScale hLight hCorner₀ hCorner₁ hBig hBudget⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
