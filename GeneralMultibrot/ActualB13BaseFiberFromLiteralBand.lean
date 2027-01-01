/-  Apply the full physical/model raw-fiber theorem to the
literal Band and its Mate, rather than selecting new strips. -/
module
public import GeneralMultibrot.ActualB13ActualBaseRankFullFiberPacket
public import GeneralMultibrot.ActualB13OriginalPairedStageBands
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCompleteRawStrip (MarkedStrip)
open GeneralMultibrot.ActualGRLocalReturnShrink (MarkedReturnData)
open GeneralMultibrot.ActualPhaseARelativeAttachment (ReturnGeom)
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets (ModelChart)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3900000

theorem actual_base_fiber_from_literal_original_band {d N n:ℕ}(hd:2≤d)(hN:0<N)(hn:0<n)
    {a:ℂ}(ha:a∈RepellingInfinite d)(T:TrackedReturn d hd a N)(Ca:ModelChart T)
    (P:MarkedReturnData d (N*n) a)(hSub:littleFill P.L⊆littleFill T.L)
    (B:OriginalRawRankBand hd a T.L)
    (hBn:B.n=n)(hBm:B.m=N*n-(N*(0+1)-1))
    (hBF:B.F=(criticalIter d a)^[N*(0+1)] ''littleFill P.L)
    (hyPer:(criticalIter d a)^[N*n] B.y=B.y)(hyK:B.y∈criticalIter d a ''littleFill P.L)
    {V V':Set ℂ}(hV:V⊆littleFill T.L)
    (hMatch:TrueGlobalMarkMatch hd a Ca.a Ca.J V V')
    (hwV:(criticalIter d a)^[N*(0+1)-1] B.y∈V)
    (hwV':Ca.J ((criticalIter d a)^[N*(0+1)-1] B.y)∈V')
    (L:LittleReturn d Ca.a n)(G:ReturnGeom L)(hFill:Ca.J ''littleFill P.L=littleFill L)
    {x:ℂ}(hAnchor:Ca.J ((criticalIter d a)^[N*(0+1)-1] B.y)=(criticalIter d Ca.a)^[0] x)
    {A' B' H':ℝ}{W':Set ℂ}(C:RawRankCensus hd Ca.a n x A' B' H' (criticalIter d Ca.a ''littleFill L) W'):
    TrueGlobalMarkMatch hd a Ca.a Ca.J (range B.R.x) (Ca.J ''range B.R.x)∧
    Ca.J ''range B.R.x=range C.v:=by
  let R:MarkedStrip hd a (N*n-(N*(0+1)-1)) B.y B.A B.B B.H
      ((criticalIter d a)^[N*(0+1)] ''littleFill P.L) B.W:=hBF ▸ (hBm ▸ B.R)
  have hRange:range R.x=range B.R.x:=by
    rw [R.filled_fiber, B.R.filled_fiber, hBm, hBF]
  have hFix:(phaseAngle B.A)^(d^(N*n))=phaseAngle B.A:=by simpa only[←hBn] using B.hFix
  have h:=actual_original_base_rank_full_model_fiber_packet hd hN hn ha T Ca P hSub B.hy hyPer hyK R B.hA hFix
    hV hMatch hwV hwV' L G hFill hAnchor C
  simpa only[hRange] using h

theorem actual_base_fiber_from_literal_original_mate {d N n M:ℕ}(hd:2≤d)(hN:0<N)(hn:0<n)
    {a b:ℂ}(hb:b∈RepellingInfinite d)
    {K:LittleReturn d a N}(T:TrackedReturn d hd b N)(Cb:ModelChart T)
    (P:MarkedReturnData d (N*n) b)(hSub:littleFill P.L⊆littleFill T.L)
    (B:OriginalRawRankBand hd a K)(D:OriginalRankBandMate T.L B M)
    (hBn:B.n=n)(hBm:B.m=N*n-(N*(0+1)-1))
    (hDF:D.F=(criticalIter d b)^[N*(0+1)] ''littleFill P.L)
    (hy:ExactPeriodicPoint d b D.y B.p)
    (hyPer:(criticalIter d b)^[N*n] D.y=D.y)(hyK:D.y∈criticalIter d b ''littleFill P.L)
    {V V':Set ℂ}(hV:V⊆littleFill T.L)
    (hMatch:TrueGlobalMarkMatch hd b Cb.a Cb.J V V')
    (hwV:(criticalIter d b)^[N*(0+1)-1] D.y∈V)
    (hwV':Cb.J ((criticalIter d b)^[N*(0+1)-1] D.y)∈V')
    (L:LittleReturn d Cb.a n)(G:ReturnGeom L)(hFill:Cb.J ''littleFill P.L=littleFill L)
    {x:ℂ}(hAnchor:Cb.J ((criticalIter d b)^[N*(0+1)-1] D.y)=(criticalIter d Cb.a)^[0] x)
    {A' B' H':ℝ}{W':Set ℂ}(C:RawRankCensus hd Cb.a n x A' B' H' (criticalIter d Cb.a ''littleFill L) W'):
    TrueGlobalMarkMatch hd b Cb.a Cb.J (range D.R.x) (Cb.J ''range D.R.x)∧
    Cb.J ''range D.R.x=range C.v:=by
  let R:MarkedStrip hd b (N*n-(N*(0+1)-1)) D.y B.A B.B B.H
      ((criticalIter d b)^[N*(0+1)] ''littleFill P.L) D.W:=hDF ▸ (hBm ▸ D.R)
  have hRange:range R.x=range D.R.x:=by
    rw [R.filled_fiber, D.R.filled_fiber, hBm, hDF]
  have hFix:(phaseAngle B.A)^(d^(N*n))=phaseAngle B.A:=by simpa only[←hBn] using B.hFix
  have h:=actual_original_base_rank_full_model_fiber_packet hd hN hn hb T Cb P hSub hy hyPer hyK R D.hA hFix
    hV hMatch hwV hwV' L G hFill hAnchor C
  simpa only[hRange] using h

end GeneralMultibrot.ActualNormalizedFilledEnd
