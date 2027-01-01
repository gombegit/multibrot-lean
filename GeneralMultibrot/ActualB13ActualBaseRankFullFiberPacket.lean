/-  Derive the exact selected original base rank's source-model
full landing match AND literal image of the same canonical
model census from the actual nested tracked return and actual
old-mark packet. The image is not inferred from d-cardinality. -/
module
public import GeneralMultibrot.ActualB13OriginalRawFiberFullMatch
public import GeneralMultibrot.ActualB13OriginalModelRankFiberImage
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualRawStripRelativeFiber GeneralMultibrot.ActualALHybridCompleteMarks
open GeneralMultibrot.ActualPhaseARelativeAttachment (ReturnGeom)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4600000

lemma actual_marked_strip_fill_cast_range {d m:ℕ}{hd:2≤d}{a y:ℂ}{A B H:ℝ}{F F' W:Set ℂ}
    (h:F=F')(R:MarkedStrip hd a m y A B H F W):
    range ((h ▸ R:MarkedStrip hd a m y A B H F' W).x)=range R.x:=by
  subst F';rfl

theorem actual_original_base_rank_full_model_fiber_packet
    {d N n p:ℕ}(hd:2≤d)(hN:0<N)(hn:0<n)
    {a y:ℂ}(ha:a∈RepellingInfinite d)(T:TrackedReturn d hd a N)(Ca:ModelChart T)
    (P:MarkedReturnData d (N*n) a)(hSub:littleFill P.L⊆littleFill T.L)
    (hy:ExactPeriodicPoint d a y p)(hYPer:(criticalIter d a)^[N*n] y=y)
    (hyK:y∈criticalIter d a ''littleFill P.L)
    {A B H:ℝ}{W:Set ℂ}
    (R:MarkedStrip hd a (N*n-(N*(0+1)-1)) y A B H
      ((criticalIter d a)^[N*(0+1)] ''littleFill P.L) W)
    (hA:A∈landingAngles d hd a y)(hFix:(phaseAngle A)^(d^(N*n))=phaseAngle A)
    {V V':Set ℂ}(hV:V⊆littleFill T.L)
    (hMatch:TrueGlobalMarkMatch hd a Ca.a Ca.J V V')
    (hwV:(criticalIter d a)^[N*(0+1)-1] y∈V)
    (hwV':Ca.J ((criticalIter d a)^[N*(0+1)-1] y)∈V')
    (L:LittleReturn d Ca.a n)(G:ReturnGeom L)(hFill:Ca.J ''littleFill P.L=littleFill L)
    {x:ℂ}(hAnchor:Ca.J ((criticalIter d a)^[N*(0+1)-1] y)=(criticalIter d Ca.a)^[0] x)
    {A' B' H':ℝ}{W':Set ℂ}
    (C:RawRankCensus hd Ca.a n x A' B' H' (criticalIter d Ca.a ''littleFill L) W'):
    TrueGlobalMarkMatch hd a Ca.a Ca.J (range R.x) (Ca.J ''range R.x)∧
    Ca.J ''range R.x=range C.v:=by
  let t:=N*(0+1)-1
  have ht1:t+1=N:=by dsimp[t];simp only[Nat.zero_add,Nat.mul_one];omega
  have htN:t<N*n:=by
    have hn':1≤n:=hn
    have h:=Nat.mul_le_mul_left N hn'
    simp only[Nat.mul_one] at h
    omega
  have ht1':t+1=N*(0+1):=by simpa only[Nat.zero_add,Nat.mul_one] using ht1
  have hF:((criticalIter d a)^[N*(0+1)] ''littleFill P.L)=((criticalIter d a)^[t+1] ''littleFill P.L):=by rw[ht1']
  let R':MarkedStrip hd a (N*n-t) y A B H ((criticalIter d a)^[t+1] ''littleFill P.L) W:=hF ▸ R
  have hR:range R'.x=range R.x:=actual_marked_strip_fill_cast_range hF R
  have hSubF:(criticalIter d a)^[t+1] ''littleFill P.L⊆littleFill T.L:=by
    rintro z ⟨w,hw,rfl⟩
    rw[ht1]
    exact littleFill_return_invariant T.L (hSub hw)
  have hM:=actual_original_raw_fiber_full_match hd hN hn htN ha T Ca P hy hYPer hyK R'
    hA hFix hSubF hV hMatch hwV hwV'
  have hImg:=actual_original_model_selected_rank_fiber hd hN hn (show 0<n from hn) T Ca P hSub hyK L G hFill hAnchor R C
  refine ⟨?_,?_⟩
  · rwa[hR] at hM
  · simpa using hImg

end GeneralMultibrot.ActualNormalizedFilledEnd
