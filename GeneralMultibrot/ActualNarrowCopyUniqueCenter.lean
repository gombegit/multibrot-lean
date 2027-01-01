/-
A genuine satellite narrow-copy locus contains at most one actual
center of its defining return period. A center in the locus has
the true little K and actual straightening to z^d, hence its marked
old divider belongs to the physical critical-value Fatou boundary.
The physical marked radial path forces its hyperbolic component's
root to be the prescribed common ray landing (uniform repelling
gap in the old wake). This distinguishes same-copy membership from
merely belonging to a large parameter wake.
-/
module
public import GeneralMultibrot.ActualSatelliteCopyStage
public import GeneralMultibrot.UnboundedActualCenterCapPhysical
public import GeneralMultibrot.ActualWakeHyperbolicSupport
public import GeneralMultibrot.CenterBoundaryMarkRadialPath
public import GeneralMultibrot.ActualLittleReturnStraightening
public import GeneralMultibrot.HyperbolicBoundaryAttachment

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualWakeHyperbolicSupport GeneralMultibrot.ActualWakeRepellingGap
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.UnboundedActualCenterCapPhysical
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterBoundaryMarkRadialPath
open GeneralMultibrot.ActualLittleReturnStraightening GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualRawPhaseCapture
namespace GeneralMultibrot.ActualNarrowCopyUniqueCenter
set_option maxHeartbeats 2400000

theorem actual_narrow_copy_center_unique {d p q:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a w:ℂ}(P:Stage hd E a p q)(hw:IsCenter d w (p*q))(hwCopy:w∈P.copy):
    w=P.center:=by
  let n:=p*q
  have hn:0<n:=P.pos
  have hn2:2≤n:=by have:=P.q_ge;have:=P.xExact.1;dsimp [n];nlinarith
  have hPar:P.r∈parabolicReturnParameters d n:=by
    refine ⟨P.rootPoint,⟨hn,(show IsPeriodicPt (criticalIter d P.r) p P.rootPoint from P.rootExact.periodic.2).mul_const q⟩,?_⟩
    rw [show n=p*q by rfl,cycleMultiplier_multiple P.rootExact.periodic,P.rootPrimitive.pow_eq_one]
  have hwL:=actual_center_mem_locus hd hw
  have hwH:w∈hyperbolicLocus d:=hw.hasAttractingCycle hd
  have hwNe:w≠P.r:=by intro he;exact hyperbolic_not_parabolicReturn hd hwH (show w∈parabolicReturnParameters d n by rwa [he])
  have hwW:w∈P.wake:=(P.copy_in_wake_or_root hwCopy).2.resolve_right
    (by simpa only [mem_singleton_iff] using hwNe)
  obtain ⟨y,hy,hyRep,hyA,hyB,_,L,hLU,hVc,hVb,hVf,hSkip,h0,hyK,_,_,_,_,_,_⟩:=
    P.phase hE hwCopy hwNe
  obtain ⟨b,χ,hb,hχ0,J,V0,hJc,hJi,hV0o,hK0h,hV0U,hConj,hχ,_,hJo,_⟩:=
    actual_little_return_straightening_open hd hn L hLU hVc hVb hVf hSkip h0
  have hJ0:J 0=0:=(hχ ⟨0,h0⟩).symm.trans hχ0
  have hImage:J '' littleFill L=filledJuliaSet d b:=by
    ext z;constructor
    · rintro ⟨v,hv,rfl⟩
      rw [←hχ ⟨v,hv⟩]
      exact (χ ⟨v,hv⟩).2
    · intro hz
      obtain ⟨v,hv⟩:=χ.surjective ⟨z,hz⟩
      exact ⟨v,v.2,(hχ v).symm.trans (congrArg Subtype.val hv)⟩
  let T:HybridGeom (a:=b) L J V0:=⟨hb,hJ0,hJc,hJi,hJo,hV0o,hK0h,hV0U,hConj,hImage⟩
  have hKfat:littleFill L⊆closure (fatouComponent d w 0):=
    (actual_center_little_fill_in_basin_closure hd hw L h0 T).2
  have hyCl:y∈closure (fatouComponent d w w):=by
    have hh:=image_mono (f:=criticalIter d w) hKfat hyK
    have he:criticalIter d w '' closure (fatouComponent d w 0)=closure (fatouComponent d w w):=by
      have hfw:criticalIter d w 0=w:=by simp [criticalIter,zero_pow (by omega:d≠0)]
      simpa [phaseFatou,hfw] using phase_iterate_closure_image hd hw 0 1
    rwa [he] at hh
  have hyJ:y∈frontier (filledJuliaSet d w):=
    landing_mem_boundary hd (globalChart d hd) hw.mem_multibrotSet (norm_phaseAngle P.A) hyA
  have hyFat:y∈frontier (fatouComponent d w w):=by
    rw [frontier, (fatouComponent_isOpen _ _ _).interior_eq]
    refine ⟨hyCl,?_⟩
    intro hyU
    exact disjoint_left.1 disjoint_interior_frontier (connectedComponentIn_subset _ _ hyU) hyJ
  have hyN:PeriodicPointOfPeriod d w y n:=⟨hn,(show IsPeriodicPt (criticalIter d w) p y from hy.periodic.2).mul_const q⟩
  have hyRepN:1<‖cycleMultiplier d w y n‖:=by
    rw [show n=p*q by rfl,cycleMultiplier_multiple hy.periodic,norm_pow]
    exact one_lt_pow₀ hyRep (by have:=P.q_ge;omega:q≠0)
  obtain ⟨r,hr,hrP,C,Z,hC0,hZ0,hC,hZ,hHyp,hFix,hEnd,hNe,hNorm⟩:=
    actual_center_boundary_mark_radial_path hd hw hn2 hyFat hyN.2 hyRepN
  have h0' : (0:ℝ)∈Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  have hCA:P.A∈landingAngles d hd (C 0) (Z 0):=by rwa [hC0,hZ0]
  have hCB:P.B∈landingAngles d hd (C 0) (Z 0):=by rwa [hC0,hZ0]
  have hLR:=actual_two_rays_continue_along_hyperbolic_radial_path hd E hE hC hZ hHyp hFix
    (norm_phaseAngle P.A) (norm_phaseAngle P.B) hn P.AP P.BP hCA hCB
  let H:=connectedComponentIn (hyperbolicLocus d) w
  have hCImg:IsPreconnected (C '' Ico 0 1):=isPreconnected_Ico.image C hC
  have hCsub:C '' Ico 0 1⊆hyperbolicLocus d:=by rintro _ ⟨t,ht,rfl⟩;exact hHyp t ht
  have hCH(t:ℝ)(ht:t∈Ico 0 1):C t∈H:=by
    have h:=hCImg.subset_connectedComponentIn (mem_image_of_mem C h0') hCsub (mem_image_of_mem C ht)
    rwa [hC0] at h
  have hHW:H⊆P.wake:=(actual_hyperbolic_component_inside_wake hd E hwH hPar
    P.leftRay.2.2 P.rightRay.2.2 hwW).trans sdiff_subset
  have hEv:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ico 0 1:=Ico_mem_nhdsLT zero_lt_one
  have hrCl:r∈closure P.wake:=mem_closure_of_tendsto hEnd (hEv.mono fun t ht=>hHW (hCH t ht))
  have hrM:r∈multibrotSet d:=hyperbolicComponent_closure_subset_multibrot hd w hr
  have hrNot:r∉P.wake:=by
    intro hrW
    obtain ⟨δ,hδ,K,hK,hGap⟩:=actual_wake_uniform_repelling_gap hd E hE (norm_phaseAngle P.A) hn P.AP
      P.wake_open P.wakeColand hrW
    have hev:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),K≤‖cycleMultiplier d (C t) (Z t) n‖:=by
      filter_upwards [hEv,hEnd.eventually (ball_mem_nhds r hδ)] with t ht hnear
      have hL:=(hLR t ht).1
      have htM:=attracting_mem_multibrotSet hd (hHyp t ht)
      have hL':Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) (C t) (phaseAngle P.A) n)
          (𝓝[>] 0) (𝓝 (Z t)):=by
        apply hL.congr'
        exact Eventually.of_forall fun _=>by rw [actualPeriodicRay,dite_eq_left htM]
      exact (hGap (C t) hnear (hNe t ht) (Z t) hL').le
    exact (not_le_of_gt hK) (ge_of_tendsto hNorm hev)
  have hrCut:r∈P.cut:=(CutTopology.closure_comp P.line.1 _ hrCl).resolve_left hrNot
  have hrEq:r=P.r:=by
    have h:r∈({P.r}:Set ℂ):=by rw [←P.line.2];exact ⟨hrM,hrCut⟩
    exact h
  have hcL:=actual_center_mem_locus hd P.centerExact
  have hComp:=same_period_hyperbolic_closure_intersect_eq hd hwL hcL (hrEq ▸ hr) P.rootInCenterClosure
  obtain ⟨z,hz,hUn⟩:=hyperbolicComponent_unique_center hd hwL
  have hW:w=z:=hUn w ⟨mem_connectedComponentIn hwH,hw⟩
  have hC':P.center=z:=hUn _ ⟨by rw [hComp];exact mem_connectedComponentIn (P.centerExact.hasAttractingCycle hd),P.centerExact⟩
  exact hW.trans hC'.symm

end GeneralMultibrot.ActualNarrowCopyUniqueCenter
