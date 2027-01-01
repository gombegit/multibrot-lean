/- Actual common primitive-copy recognition from the propagated periodic landing closure invariant; no global rational impression singleton theorem. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedRootSeed
public import GeneralMultibrot.ActualPrimitiveTrackedPeriodicMajor
public import GeneralMultibrot.ActualPrimitiveClosedAngleGapCollapse
public import GeneralMultibrot.ActualPrimitiveRecognizedTrackedCopy
public import GeneralMultibrot.ActualPeriodicLandingClosureInvariant

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualAKLSGlobalHybridChart GeneralMultibrot.ActualHybridPeriodicAccess
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualPrimitiveFixedRootSeed GeneralMultibrot.ActualPrimitiveTrackedPeriodicMajor
open GeneralMultibrot.ActualPrimitiveRegularRootCoverage GeneralMultibrot.ActualPrimitivePhaseAngledCycle
open GeneralMultibrot.ActualPrimitivePhaseFamilyInfinite GeneralMultibrot.ActualPrimitiveClosedAngleGapCollapse
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualPeriodicLandingClosureInvariant GeneralMultibrot.RationalRayLanding
namespace GeneralMultibrot.ActualPrimitiveTrackedCopyFromEndpointClosure
set_option maxHeartbeats 3500000

theorem actual_primitive_tracked_common_copy_from_endpoint_closure {d p:ℕ}
    (hd:2≤d)(hp:2≤p)(E:ExteriorData d)(hE:∀z,E.chart z=parameterPhi d hd z)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b)(T:TrackedReturn d hd a p)
    (hDis:∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d a)^[i] ''littleFill T.L)
      ((criticalIter d a)^[j] ''littleFill T.L))
    (hClosed:PeriodicLandingClosed hd a (littleFill T.L)):
    Nonempty (ActualRecognizedTrackedPrimitiveCopy (p:=p) hd a b):=by
  classical
  have hp0:0<p:=by omega
  obtain ⟨C,μ,α,hQC,hα,hInf⟩:=actual_global_normalized_model_chart_exists hd hp0 ha T
  have hJ:IsHomeomorph C.J:=hQC.1.1
  obtain ⟨x,hx,u,v,hu,hv,hup,hvp,huL,hvL,hvLim⟩:=
    actual_primitive_fixed_root_seed hd hp ha T C hJ hDis
  have hRoots:=actual_regular_intrinsic_root_cover hd hp0 ha T C hx hu hv hup hvp huL hvL hvLim
  let S:=actualEventualAnglesAt (c:=a) hd (littleFill T.L)
  have hInfinite:S.Infinite:=actual_root_coverage_infinite hd hv
    (R:=fun r t=>globalPhi d hd C.a (C.J (rayPt (fun q=>globalChi d hd q.1 q.2) a r t)))
    (fun m z hz=>by obtain ⟨r,hr,_,hR⟩:=hRoots m z hz;exact ⟨r,hr,hR⟩)
  obtain ⟨A,B,G,hB1,hAP,hBP⟩:=actual_tracked_primitive_periodic_major hd hp ha.1 T hDis hInfinite
  obtain ⟨z,hzP,hzJ,hAL⟩:=periodic_ray_lands hd (globalChart d hd) ha.1
    (norm_phaseAngle A) hp0 hAP
  obtain ⟨w,hwP,hwJ,hBL⟩:=periodic_ray_lands hd (globalChart d hd) ha.1
    (norm_phaseAngle B) hp0 hBP
  have hz:z∈littleFill T.L:=hClosed hp0 hzP (E:=S)
    (fun _ hv=>hv.1) (fun _ hv=>hv.2.2) G.left hAL
  have hw:w∈littleFill T.L:=hClosed hp0 hwP (E:=S)
    (fun _ hv=>hv.1) (fun _ hv=>hv.2.2) G.right hBL
  obtain ⟨uA,huA,huAP,huALim,huAL⟩:=hybrid_periodic_ray_transfer (m:=1) hd hp0 one_pos
    ha.1 C.ha.1 T.L C.Jc C.Ji C.Vo C.KV C.VU C.Conj C.Img hz
    (norm_phaseAngle A) (by simpa only[Nat.mul_one] using hAP) hAL
  obtain ⟨uB,huB,huBP,huBLim,huBL⟩:=hybrid_periodic_ray_transfer (m:=1) hd hp0 one_pos
    ha.1 C.ha.1 T.L C.Jc C.Ji C.Vo C.KV C.VU C.Conj C.Img hw
    (norm_phaseAngle B) (by simpa only[Nat.mul_one] using hBP) hBL
  have hEqual:uA=uB:=actual_primitive_gap_end_phases_equal hd ha.1 C.ha.1
    (tracked_fill_subset_global hp0 T) hJ C.Img hα hInf G.lt hB1 huA huB hv huALim huBLim
    (Ω:=S) (fun s hs hsS=>G.empty s hs (subset_closure hsS)) hRoots
  have hzEq:z=w:=by
    apply hJ.injective
    rw[hEqual] at huAL
    exact tendsto_nhds_unique huAL huBL
  have hzp:ExactPeriodicPoint d a z p:=by
    let f:=criticalIter d a
    have hFix:IsPeriodicPt f p z:=hzP
    let m:=minimalPeriod f z
    have hm0:0<m:=hFix.minimalPeriod_pos hp0
    have hmle:m≤p:=hFix.minimalPeriod_le hp0
    have hmFix:f^[m] z=z:=isPeriodicPt_minimalPeriod f z
    refine ⟨hp0,le_antisymm hmle ?_⟩
    by_contra! h
    have hZ:z∈f^[0] ''littleFill T.L:=by simpa using hz
    exact disjoint_left.1 (hDis 0 hp0 m h hm0.ne) hZ ⟨z,hz,hmFix⟩
  have hA:A∈landingAngles d hd a z:=hAL
  have hB:B∈landingAngles d hd a z:=hzEq.symm ▸ hBL
  exact actual_recognized_tracked_primitive_copy hd hp E hE ha hb hCut T hz hzp hA hB
    (phaseAngle_ne_of_strict_turn G.lt hB1) hAP

end GeneralMultibrot.ActualPrimitiveTrackedCopyFromEndpointClosure
