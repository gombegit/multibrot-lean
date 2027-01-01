/-
Physical center/parent component membership in the preceding actual
satellite copy. This does not infer center membership from mere wake
membership. The younger root point is a genuine old narrow survivor;
its nonrepelling phase is continued through the ACTUAL parent
hyperbolic component. The attracting marked-return capture argument
then forces all parent parameters, in particular its center, into
the preceding narrow survivor locus.
-/
module
public import GeneralMultibrot.ActualSatelliteCopyNestingStrong
public import GeneralMultibrot.ActualStageAttractingAnchorCopy
public import GeneralMultibrot.ActualClosedAttractingPhaseAnchor
public import GeneralMultibrot.ActualWakeHyperbolicSupport

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualSatelliteCopyNestingStrong
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualSatelliteCopyNesting
open GeneralMultibrot.ActualStageAttractingAnchorCopy GeneralMultibrot.ActualClosedAttractingPhaseAnchor
open GeneralMultibrot.ActualWakeHyperbolicSupport GeneralMultibrot.ActualConnectedNarrowAnchor
open GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.ActualRawPhaseCapture
namespace GeneralMultibrot.ActualConsecutiveParentComponentCopy
set_option maxHeartbeats 2600000

theorem actual_consecutive_parent_component_inside_copy {d p q s:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a w:ℂ}(P:Stage hd E a p q)(C:Stage hd E a (p*q) s)
    (hConn:IsConnected C.copy)(hw:IsCenter d w (p*q))
    (hwr:C.r∈closure (connectedComponentIn (hyperbolicLocus d) w)):
    connectedComponentIn (hyperbolicLocus d) w⊆P.copy:=by
  let n:=p*q
  let H:=connectedComponentIn (hyperbolicLocus d) w
  have hn:0<n:=P.pos
  obtain ⟨hCP,hNest,X,hXc,hRootMu,hX⟩:=actual_consecutive_satellite_copies_nested_strong hd E hE P C hConn
  have hrC:C.r∈C.copy:=(C.compact_root hE).2
  have hrW:C.r∈P.wake:=hNest hrC
  have hMcl:closure H⊆multibrotSet d:=hyperbolicComponent_closure_subset_multibrot hd w
  have hHM:H⊆multibrotSet d:=subset_closure.trans hMcl
  obtain ⟨u,huW,huH⟩:=mem_closure_iff_nhds.1 hwr P.wake (P.wake_open.mem_nhds hrW)
  have hHsub:H⊆P.wake:=by
    have hHG:=actual_hyperbolic_component_inside_wake hd E (connectedComponentIn_subset _ _ huH)
      (show P.r∈parabolicReturnParameters d n from by
        refine ⟨P.rootPoint,⟨hn,(show IsPeriodicPt (criticalIter d P.r) p P.rootPoint from P.rootExact.periodic.2).mul_const q⟩,?_⟩
        rw [show n=p*q by rfl,cycleMultiplier_multiple P.rootExact.periodic,P.rootPrimitive.pow_eq_one])
      P.leftRay.2.2 P.rightRay.2.2 huW
    rw [←connectedComponentIn_eq huH] at hHG
    exact hHG.trans sdiff_subset
  have hRootN:‖cycleMultiplier d C.r (X C.r) n‖≤1:=by
    rw [hRootMu,Complex.norm_eq_one_of_pow_eq_one C.rootPrimitive.pow_eq_one (by have:=C.q_ge;omega:s≠0)]
  have hwL:=actual_center_mem_locus hd hw
  obtain ⟨Z,hZc,hZRoot,hZPer,hZIn⟩:=actual_closed_attracting_phase_anchor hd hwL hwr (hX _ hrC).1.periodic hRootN
  let T:=insert C.r H
  have hTcl:T⊆closure H:=by
    intro c hc
    rcases mem_insert_iff.1 hc with rfl|hc;exact hwr;exact subset_closure hc
  have hT:T⊆multibrotSet d:=hTcl.trans hMcl
  have hTc:IsPreconnected T:=isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) hTcl
  have hTW:T⊆P.wake:=by
    intro c hc
    rcases mem_insert_iff.1 hc with rfl|hc;exact hrW;exact hHsub hc
  let V:T→ℂ:=fun c=>Z ⟨c,hTcl c.2⟩
  have hVcont:Continuous V:=hZc.comp (continuous_subtype_val.subtype_mk _)
  have hVn(c:T):PeriodicPointOfPeriod d c (V c) n:=hZPer ⟨c,hTcl c.2⟩
  have hVmu(c:T):‖cycleMultiplier d c (V c) n‖≤1:=by
    rcases mem_insert_iff.1 c.2 with he|hc
    · have he':(⟨(c:ℂ),hTcl c.2⟩:closure H)=⟨C.r,hwr⟩:=Subtype.ext he
      dsimp [V]
      rw [he',he,hZRoot]
      exact hRootN
    · exact (hZIn ⟨c,hTcl c.2⟩ hc).2.le
  have hOld(c:T):∃ y:ℂ,ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
      P.A∈landingAngles d hd c y∧P.B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a P.x j)=landingAngles d hd c (orbitPoint d c y j))∧
      (c:ℂ)∈gapSector hd c y P.A P.B∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),α∉Ioo P.A P.B)∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),
        Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) (gapSector hd c y P.A P.B)):=
    P.mark hE (hT c.2) (hTW c.2)
  choose Y hY using hOld
  have hYn(c:T):PeriodicPointOfPeriod d c (Y c) n∧1<‖cycleMultiplier d c (Y c) n‖:=by
    refine ⟨⟨hn,(show IsPeriodicPt (criticalIter d c) p (Y c) from (hY c).1.periodic.2).mul_const q⟩,?_⟩
    rw [show n=p*q by rfl,cycleMultiplier_multiple (hY c).1.periodic,norm_pow]
    exact one_lt_pow₀ (hY c).2.1 (by have:=P.q_ge;omega:q≠0)
  have hVY(c:T):V c≠Y c:=by
    intro he
    have h:=hVmu c
    rw [he] at h
    exact (not_lt_of_ge h) (hYn c).2
  have hSeed:∃t:T,V t∈narrowPuzzle hd t n P.A P.B:=by
    let r:T:=⟨C.r,mem_insert _ _⟩
    have he:V r=X C.r:=hZRoot
    exact ⟨r,by rw [he];exact (hX _ hrC).2.1⟩
  have hAnch:=actual_connected_fixed_anchor_narrow hd hn hT hTc P.AB P.B1 P.AP P.BP P.AM hYn
      (fun c=>(hY c).2.2.1) (fun c=>(hY c).2.2.2.1)
      (fun c=>(hY c).2.2.2.2.2.1)
      (fun c=>(hY c).2.2.2.2.2.2.1) (fun c=>(hY c).2.2.2.2.2.2.2)
      hVcont (fun c=>(hVn c).2) (fun c=>periodic_point_filled hd (hVn c)) hVY hSeed
  intro c hc
  let t:T:=⟨c,mem_insert_of_mem _ hc⟩
  have hμ:‖cycleMultiplier d c (V t) n‖<1:=(hZIn ⟨c,hTcl t.2⟩ hc).2
  exact actual_stage_attracting_anchor_forces_copy hd E hE P (hHM hc) (hHsub hc) (hVn t) hμ (hAnch t)

end GeneralMultibrot.ActualConsecutiveParentComponentCopy
