/- The actual whole relative old-ray family is transferred
through the SAME locally conjugating fixed prefix chart.
Its original PL collar may be shrunk into the true V0
without changing the physical filled set. This discharges
the whole-domain conjugacy premise of the Stage comparison;
no global hybrid conjugacy is assumed. -/
module
public import GeneralMultibrot.ActualB13RelativeStageOldRayFamily
public import GeneralMultibrot.ActualB13OriginalRelativeStageResidues
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

def markedReturnOfTracked {d n:ℕ}{hd:2≤d}{c:ℂ}(T:TrackedReturn d hd c n):MarkedReturnData d n c:=
  ⟨T.L,T.hU,T.hVc,T.hVb,T.hVf,T.hSkip,T.h0⟩

theorem actual_relative_stage_old_match_local_chart {d N p q:ℕ}(hd:2≤d)(hN:0<N)(hp:0<p)(hq:2≤q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)
    (T:TrackedReturn d hd c N)(Ca:ModelChart T)(J:ℂ≃ₜℂ)(hJ:∀z,J z=Ca.J z)
    (Old:MarkedReturnData d (N*p) c)(Child:MarkedReturnData d ((N*p)*q) c)
    (hOld:littleFill Old.L⊆littleFill T.L)(hChild:littleFill Child.L⊆littleFill Old.L)
    (hy:ExactPeriodicPoint d c y (N*p))(hyK:y∈criticalIter d c '' littleFill Child.L)
    {A B:ℝ}(hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hNe:phaseAngle A≠phaseAngle B)(hPer:(phaseAngle A)^(d^((N*p)*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→(N*p)*q≤k):
    let f:=criticalIter d c
    let z₀:=f^[N*p-1] y
    let V:=range (fun i:Fin p=>f^[N*(i.val+1)] z₀)
    V⊆littleFill T.L∧TrueGlobalMarkMatch hd c Ca.a J V (J '' V):=by
  intro f z₀ V
  let P:=markedReturnOfTracked T
  obtain ⟨P',hFill,hCompact,hV0⟩:=actual_little_return_shrink_into_open hd hN P Ca.Vo Ca.KV
  have hPV:P'.L.U⊆Ca.V0:=(subset_closure.trans P'.L.closureIn).trans (subset_closure.trans hV0)
  have hConj:∀z∈P'.L.U,J (f^[N] z)=criticalIter d Ca.a (J z):=by
    intro z hz
    simpa only[hJ] using Ca.Conj z (hPV hz)
  have hFill':littleFill P'.L=littleFill T.L:=hFill
  have hImg:J '' littleFill P'.L=filledJuliaSet d Ca.a:=by
    rw[hFill'];simpa only[hJ] using Ca.Img
  have hPG:littleFill T.L⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hN T.L
    (mem_littleCycle.2 ⟨0,hN,z,hz,rfl⟩)
  have hOld':littleFill Old.L⊆littleFill P'.L:=hFill'.symm ▸ hOld
  have hz0:z₀∈littleFill Child.L:=actual_original_stage_zero_anchor_in_child
    (Nat.mul_pos hN hp) (by omega) Child.L hy.periodic.2 hyK
  have hzT:z₀∈littleFill T.L:=hOld (hChild hz0)
  have hV:V⊆littleFill T.L:=by
    rintro _ ⟨i,rfl⟩
    have H:MapsTo (f^[N]) (littleFill T.L) (littleFill T.L):=fun _ hz=>littleFill_return_invariant T.L hz
    simpa only[Function.iterate_mul] using H.iterate (i.val+1) hzT
  exact ⟨hV,actual_relative_stage_complete_old_ray_family hd hN hp hq hc Ca.ha P' Old Child hOld' hChild hy hyK
    hA hB hNe hPer hMin J hConj hImg (hFill'.symm ▸ hPG)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
