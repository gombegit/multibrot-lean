/-
Attracting fixed anchor of an actual old-period narrow source forces
the genuine narrow-copy recurrence. Proper-return Fatou capture
is applied before constructing the critical-zero LittleReturn, so
no old-copy membership is assumed on the hyperbolic component.
-/
module
public import GeneralMultibrot.ActualRestrictedAttractingCapture
public import GeneralMultibrot.ActualSatelliteCopyStage

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualRestrictedAttractingCapture GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualNarrowSampleComponent
open GeneralMultibrot.ActualWakeNarrowCopyReturn GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualRawReturnGeometry GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualBackwardSectorChain GeneralMultibrot.ActualCriticalValuePullZero
open GeneralMultibrot.ActualHybridMarkedAccess GeneralMultibrot.ActualRawPhaseCapture
open GeneralMultibrot.ActualValuePhaseRawCore
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualReturnDegree
namespace GeneralMultibrot.ActualStageAttractingAnchorCopy
set_option maxHeartbeats 2200000

theorem actual_stage_attracting_anchor_forces_copy {d p q:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(S:Stage hd E a p q){c b:ℂ}(hc:c∈multibrotSet d)(hcW:c∈S.wake)
    (hb:PeriodicPointOfPeriod d c b (p*q))(hμ:‖cycleMultiplier d c b (p*q)‖<1)
    (hbW:b∈narrowPuzzle hd c (p*q) S.A S.B):
    c∈S.copy:=by
  let n:=p*q
  let f:=criticalIter d c
  let F:=f^[n]
  have hn:0<n:=S.pos
  obtain ⟨y,hy,hyRep,hyA,hyB,_,hcS,hEx,hAvoid⟩:=S.mark hE hc hcW
  have hFix:F y=y:=(show IsPeriodicPt f p y from hy.periodic.2).mul_const q
  have hRep:1<‖cycleMultiplier d c y n‖:=by
    rw [show n=p*q by rfl,cycleMultiplier_multiple hy.periodic,norm_pow]
    exact one_lt_pow₀ hyRep (by have:=S.q_ge;omega:q≠0)
  let R:=sectorBelow hd c S.A S.B 1 y
  let W:=narrowPuzzle hd c n S.A S.B
  let t:=narrowSample hd c n S.A S.B
  have hW:W=connectedComponentIn (F⁻¹' R) t:=
    actual_narrow_puzzle_eq_raw_component hd hc S.AB S.B1 hyA hyB S.AP
  have ht:F t∈R:=actual_narrow_sample_in_raw_source hd hc S.AB S.B1 hyA hyB S.AP
  have htW:t∈W:=by rw [hW];exact mem_connectedComponentIn ht
  have hContact:y∈closure W:=by
    rw [hW]
    exact actual_narrow_sample_contacts_mark hd hc S.AB S.B1 one_pos hyA hyB S.AP (mem_connectedComponentIn ht)
  obtain ⟨V,hVo,hVc,hVb,hVf,hyV,hcV,hRV,hCap,hEarlier,hNest,hInj⟩:=
    actual_characteristic_raw_return hd hn hc S.AB S.B1 one_pos hyA hyB S.AP S.AM hFix hRep hcS hEx hAvoid
  let U:=connectedComponentIn (F⁻¹' V) y
  have hUeq:U=backwardSource d c n 0 V y:=by simp [U,F,f,backwardSource]
  have hWU:W⊆U:=by
    have hIns:insert y W⊆F⁻¹' V:=by
      intro z hz
      rcases mem_insert_iff.1 hz with he|hz
      · subst z
        change F y∈V
        rwa [hFix]
      · exact hRV (show z∈F⁻¹' R from (hW.symm ▸ connectedComponentIn_subset _ _) hz)
    have hK:IsPreconnected (insert y W):=(show IsPreconnected W from hW.symm ▸ isPreconnected_connectedComponentIn).subset_closure
      (subset_insert _ _) (by intro z hz;rcases mem_insert_iff.1 hz with rfl|hz;exact hContact;exact subset_closure hz)
    exact (subset_insert _ _).trans (hK.subset_connectedComponentIn (mem_insert _ _) hIns)
  have hUnest:closure U⊆V:=hUeq ▸ hNest
  have hGinj:InjOn (f^[n-1]) U:=hUeq ▸ hInj
  have hbU:b∈U:=hWU hbW
  have hCapture:∀j:ℕ,F^[j] c∈U:=
    actual_restricted_attracting_critical_value_survives hd hn hVo hVb hVf hFix hyV
      (subset_closure.trans hUnest) hGinj hb hμ hbU
  have hcU:c∈U:=by simpa using hCapture 0
  have hEq:U=connectedComponentIn (F⁻¹' V) c:=connectedComponentIn_eq hcU
  obtain ⟨L,hLV,hLU,hLsub,hLVb,hLVf,h0,hSkip,hLK,hGK,hPhase⟩:=
    actual_pull_zero_return hd c hn hVo hVc hVb hVf hcV (hEq ▸ hUnest) (hEq ▸ hGinj) (fun j=>hEq ▸ hCapture j)
  let K:=f '' littleFill L
  have hK1eq:K={z:ℂ|∀j:ℕ,F^[j] z∈U}:=by
    dsimp only [K]
    rw [hEq]
    simpa using hPhase 1 one_pos
  have hK1U:K⊆U:=by
    intro z hz
    rw [hK1eq] at hz
    simpa using hz 0
  have hRet:MapsTo F K K:=by
    intro z hz
    rw [hK1eq] at hz ⊢
    intro j
    simpa only [←iterate_succ_apply] using hz (j+1)
  have hyK:y∈K:=by
    rw [hK1eq]
    intro j
    rw [(show IsFixedPt F y from hFix).iterate j]
    exact mem_connectedComponentIn (by change F y∈V;rwa [hFix])
  have hcK:c∈K:=by rw [hK1eq];exact hCapture
  have hLVc:IsPreconnected L.V:=by rw [hLV];exact critical_preimage_connected hd c hVo hVc hcV
  have hK0:littleFill L⊆filledJuliaSet d c:=fun z hz=>
    littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,z,hz,by simp⟩)
  have hKK:K⊆filledJuliaSet d c:=by
    rintro _ ⟨z,hz,rfl⟩
    change z∈criticalIter d c ⁻¹' filledJuliaSet d c
    rw [preimage_filledJuliaSet hd];exact hK0 hz
  have hNC:=actual_marked_phase_noncut_of_actual_return hd hn hc L hLsub hLVc hLVb hLVf hSkip h0 hyK hyA S.AP
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,S.A)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hyA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,S.B)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hyB
  have hcR:c∈R:=⟨hcS,by
    change greenPotential d c c<1
    rw [greenPotential_zero_of_mem_filled hd (hKK hcK)];norm_num⟩
  have hKcap:K⊆closure R:=(actual_little_phase_truncated_incidence hd hc S.AB S.B1 one_pos hAL hBL hcK hKK hNC hcR).2
  have hRo:IsOpen R:=(actual_truncated_sector_jordan_domain hd hc one_pos S.AB S.B1 hAL hBL).isOpen
  have hRc:IsPreconnected R:=actual_truncated_left_sector_preconnected hd hc S.AB S.B1 one_pos hAL hBL
  have hCore:IsPreconnected (U∩F⁻¹' R):=by
    rw [hUeq]
    exact backward_raw_core_connected hd c y hVo hVc hVb hVf hFix hyV hn hEarlier hRo hRc hcR hRV
  have hWEq:W=U∩F⁻¹' R:=by
    apply subset_antisymm (fun z hz=>⟨hWU hz,by rw [hW] at hz;exact connectedComponentIn_subset _ _ hz⟩)
    rw [hW]
    exact hCore.subset_connectedComponentIn ⟨hWU htW,ht⟩ inter_subset_right
  have hUo:IsOpen U:=(hVo.preimage (return_continuous d c n)).connectedComponentIn
  have hCls:K⊆closure W:=by
    intro z hz
    rw [hWEq]
    exact selected_boundary_lift_in_raw_core_closure (return_continuous d c n) (ActualMarkedPreimageIsolation.iterate_isOpenMap hd c n)
      hUo (hK1U hz) (hKcap (hRet hz))
  refine ⟨hc,Or.inr ⟨hcW,?_⟩⟩
  intro j
  have he:F^[j] c=criticalOrbit d c (n*j+1):=by
    change (f^[n])^[j] c=f^[n*j+1] 0
    rw [←iterate_mul,iterate_succ_apply,show f 0=c from criticalIter_zero (by omega:d>0) c]
  rw [←he]
  exact hCls ((hRet.iterate j) hcK)

end GeneralMultibrot.ActualStageAttractingAnchorCopy
