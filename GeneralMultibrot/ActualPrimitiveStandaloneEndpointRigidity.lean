/- Actual primitive-copy recognition and diameter shrink using the propagated endpoint closure invariant and fixed-center linked census. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonCenterCopyRigidity
public import GeneralMultibrot.ActualB13MarkedPrimitiveSubsequence
public import GeneralMultibrot.ActualPrimitiveTrackedCopyFromEndpointClosure
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualGlobalMixedCensus
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualMarkedMixedDividingCensus
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPrimitivePhaseAngledCycle
open GeneralMultibrot.ActualPrimitiveCommonCenterCopyRigidity
open GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.PreperiodicParameterLanding (canonicalExteriorData canonicalExteriorData_eq)
open GeneralMultibrot.ActualPrimitiveTrackedCopyFromEndpointClosure
open GeneralMultibrot.ActualPeriodicLandingClosureInvariant
namespace GeneralMultibrot.ActualPrimitiveStandaloneEndpointRigidity
set_option maxHeartbeats 5000000

theorem actual_marked_primitive_pair_rigid_from_left_endpoint_closure {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b)
    (V:ℕ→MixedState d hd a b)
    (hEndpoint:∀i,PeriodicLandingClosed hd a (littleFill (V i).2.base.left.L))
    (hNext:∀i,DividingMixedNext (V i) (V (i+1)))
    (hMany:∀N:ℕ,∃i≥N,MarkedPhysicalPrimitiveStep (V i) (V (i+1))):a=b:=by
  classical
  obtain ⟨P⟩:=actual_marked_primitive_subsequence V ha hb hNext hMany
  let p:ℕ→ℕ:=fun k=>(V (P.i k+1)).1
  have hp:StrictMono p:=P.perMono
  have hp2(k:ℕ):2≤p k:=by
    change 2≤(V (P.i k+1)).1
    rw[(P.witness k).child]
    change 2≤(V (P.i k)).1*(P.witness k).s
    exact (P.witness k).hs.trans (Nat.le_mul_of_pos_left _ (V (P.i k)).2.base.hn)
  let E:=canonicalExteriorData d hd
  have hE:=canonicalExteriorData_eq d hd
  have hCopy(k:ℕ):Nonempty (RecognizedCommonPrimitiveCopy hd (p k) a b):=by
    let T:TrackedReturn d hd a (p k):=(V (P.i k+1)).2.base.left
    have hDis:∀i<p k,∀j<p k,i≠j→Disjoint ((criticalIter d a)^[i] ''littleFill T.L)
        ((criticalIter d a)^[j] ''littleFill T.L):=P.allA k
    obtain ⟨C⟩:=actual_primitive_tracked_common_copy_from_endpoint_closure hd (hp2 k) E hE
      ha hb hCut T hDis (hEndpoint (P.i k+1))
    exact ⟨⟨C.center,C.centerExact,C.W,C.hA,C.hB⟩⟩
  exact actual_deep_rigidity_from_recognized_primitive_copies hd hp hp2 (fun k=>Classical.choice (hCopy k))

end GeneralMultibrot.ActualPrimitiveStandaloneEndpointRigidity
