/- One physical Stage obtained from the ORIGINAL genuine paired
raw recursion has exact critical-zero survivor equalities at
BOTH parameters, and the actual phase-zero dividing vertices
and full characteristic portrait correspond. No independent
normalized Stage or alternate child fill is introduced. -/
module
public import GeneralMultibrot.ActualGRModelStageRealization
public import GeneralMultibrot.ActualPairedPhysicalStageTowerMarked
public import GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRModelStageRealization
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualStageFromPhysicalReturnStrong GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualLittleFillCanonicalEquality GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatelliteCensus
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3800000

theorem actual_stage_root_excluded_repelling_infinite {d p q:ℕ}{hd:2≤d}{E:ExteriorData d}{a c:ℂ}
    (S:Stage hd E a p q)(hc:c∈RepellingInfinite d):c≠S.r:=by
  intro he
  subst c
  have hFix:PeriodicPointOfPeriod d S.r S.rootPoint (p*q):=
    ⟨S.pos,(show IsPeriodicPt (criticalIter d S.r) p S.rootPoint from S.rootExact.periodic.2).mul_const q⟩
  have h:=hc.2.1 S.rootPoint (p*q) hFix
  rw[cycleMultiplier_multiple S.rootExact.periodic q,S.rootPrimitive.pow_eq_one,norm_one] at h
  exact lt_irrefl _ h

theorem actual_stage_exact_fill_of_marked_tracked {d p q:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c){a c y:ℂ}
    (S:Stage hd E a p q)(hc:c∈RepellingInfinite d)(hCopy:c∈S.copy)
    (T:TrackedReturn d hd c (p*q))(hY:y∈criticalIter d c '' littleFill T.L)
    (hFix:(criticalIter d c)^[p*q] y=y)
    (hA:S.A∈landingAngles d hd c y)(hB:S.B∈landingAngles d hd c y)
    (hChar:c∈gapSector hd c y S.A S.B):
    stageZeroSurvivor S c=littleFill T.L:=by
  have hRec:=actual_satellite_return_implies_narrow_recurrence hd S.pos hc T.L T.hU T.hVc T.hVb T.hVf
    T.hSkip T.h0 hY S.AB S.B1 hA hB S.AP hFix hChar
  obtain ⟨L,hU,hConn,hBnd,hFull,hSkip,h0,hK⟩:=actual_stage_zero_survivor_is_littleFill hd E hE S
    hCopy (actual_stage_root_excluded_repelling_infinite S hc)
  have hSub:littleFill T.L⊆littleFill L:=by
    rw[←hK]
    intro z hz
    change ∀j:ℕ,((criticalIter d c)^[p*q])^[j] (criticalIter d c z)∈
      closure (narrowPuzzle hd c (p*q) S.A S.B)
    intro j
    have hInv:MapsTo ((criticalIter d c)^[p*q]) (littleFill T.L) (littleFill T.L):=
      fun _ hz=>littleFill_return_invariant T.L hz
    apply hRec.1
    refine ⟨_,hInv.iterate j hz,?_⟩
    exact ((Commute.self_iterate (criticalIter d c) (p*q)).iterate_right j) z
  have hEq:=actual_little_fill_eq_from_containment hd S.pos T.L L T.hU hU T.hVc hConn
    T.hVb hBnd T.hVf hFull T.hSkip hSkip T.h0 (hSub.trans (littleFill_subset_U L))
  exact hK.trans hEq

theorem actual_paired_stage_from_both_tracked_exact_fills {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (L:TrackedReturn d hd a (p*q))(R:TrackedReturn d hd b (p*q))
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (hxK:x∈littleFill L.L)(hyK:y∈littleFill R.L)
    {A B:ℝ}(hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hA':A∈landingAngles d hd b y)(hNe:phaseAngle A≠phaseAngle B)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j):
    ∃W:PhysicalStage d hd E a b p q,
      stageZeroSurvivor W.S a=littleFill L.L∧stageZeroSurvivor W.S b=littleFill R.L∧
      ∃i<p, W.S.x=orbitPoint d a x i∧
        ∃w:ℂ,w=orbitPoint d b y i∧w∈criticalIter d b '' littleFill R.L∧
          W.S.A∈landingAngles d hd b w∧W.S.B∈landingAngles d hd b w∧
          (∀j:ℕ,landingAngles d hd a (orbitPoint d a W.S.x j)=landingAngles d hd b (orbitPoint d b w j)):=by
  obtain ⟨u,S,hLink,hRoot,hCopy,i,hi,hXi,hXK⟩:=
    actual_paired_satellite_stage_from_physical_return_with_parent_closure hd hq E hE ha hb hCut hx
      L.L L.hU L.hVc L.hVb L.hVf L.hSkip L.h0 hxK hA hB hNe hAP hAM
  have hAway:=actual_stage_root_excluded_repelling_infinite S hb
  have hbW:b∈S.wake:=by
    rcases (S.copy_in_wake_or_root hCopy).2 with h|h
    · exact h
    · exact False.elim (hAway (mem_singleton_iff.1 h))
  obtain ⟨w,hw,hwRep,hwA,hwB,hPortrait,hChar,_,hAvoid⟩:=S.mark hE hb.1 hbW
  have hAi:=phase_lands_iterate hd ha.1 hA i
  have hBi:=phase_lands_iterate hd hb.1 hA' i
  have hL:(d:ℝ)^i*A∈landingAngles d hd a S.x:=hXi.symm ▸ hAi
  have hP0:landingAngles d hd a S.x=landingAngles d hd b w:=by
    simpa only [orbitPoint,iterate_zero,id_eq] using hPortrait 0
  have hL':(d:ℝ)^i*A∈landingAngles d hd b w:=hP0 ▸ hL
  have hW:w=orbitPoint d b y i:=tendsto_nhds_unique hL' hBi
  have hNo:∀j:ℕ,orbitPoint d b w j∉gapSector hd b w S.A S.B:=by
    intro j hj
    have hAng:=phase_lands_iterate hd hb.1 hwA j
    exact disjoint_left.1 (hAvoid j _ hAng) (by
      exact ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩) hj
  have hWk:w∈criticalIter d b '' littleFill R.L:=by
    rw[hW]
    exact actual_global_characteristic_mark_in_little_value_phase hd hb.1 hy S.pos R.L R.hU R.hVb
      R.hVf R.hSkip R.h0 hyK hi (hW ▸ hwA) (hW ▸ hwB) (hW ▸ hChar) (hW ▸ hNo)
  obtain ⟨z,hz,_,hzA,_,_,hAchar,_,_⟩:=S.mark hE ha.1 S.aWake
  have he:z=S.x:=tendsto_nhds_unique hzA S.aLeft
  have hAfix:(criticalIter d a)^[p*q] S.x=S.x:=
    (show IsPeriodicPt (criticalIter d a) p S.x from S.xExact.periodic.2).mul_const q
  have hBfix:(criticalIter d b)^[p*q] w=w:=
    (show IsPeriodicPt (criticalIter d b) p w from hw.periodic.2).mul_const q
  have hAEq:=actual_stage_exact_fill_of_marked_tracked hd E hE S ha S.aInCopy L hXK hAfix S.aLeft S.aRight (he ▸ hAchar)
  have hBEq:=actual_stage_exact_fill_of_marked_tracked hd E hE S hb hCopy R hWk hBfix hwA hwB hChar
  exact ⟨⟨S,u,hLink,hRoot,hCopy⟩,hAEq,hBEq,i,hi,hXi,w,hW,hWk,hwA,hwB,hPortrait⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
