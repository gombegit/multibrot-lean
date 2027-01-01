/- Normalize the genuine original hybrid in an actual eligible
graph point. The full filled core and the positive Green cap are
inside the SAME old selected Q; no division by the critical value
is used (the coefficient scale is nonzero even at model 0). -/
module
public import GeneralMultibrot.ActualPrimitiveSharedCoreNestedCap
public import GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
public import GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
public import GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
public import GeneralMultibrot.ActualAKLSPolynomialQCLift
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open Set Filter Topology Metric Complex Function MeasureTheory Polynomial
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualAKLSPolynomialQCLift
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityMRMT GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualPrimitiveEligibleNormalizedHybridRoomFull
set_option maxHeartbeats 3500000

theorem actual_eligible_normalized_hybrid_room_full
    {d n:ℕ}(hd:2≤d)
    {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)
    (σ:ℂ)(L:ℝ)(Up:Set ℂ)(a:ℂ){Y:Set ℂ}{c y:ℂ}
    (hy:y∈multibrotSet d)
    (hΓ:(c,y)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y):
    coeffScale d n σ c≠0∧
    ∃H:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic H β∧H 0=0∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)∧
    ∃V:Set ℂ,IsOpen V∧Bornology.IsBounded V∧(0:ℂ)∈V∧closure V⊆X.Q∧
    ∃s>0,cap d y H s⊆V∧
      EqOn (normalizedReturn d (n+1) (coeffScale d n σ) c)
        (conjugateIter d y H) (closure V)∧
      ∃R:MarkedReturnData d (n+1) c,c∈multibrotSet d∧
        (fun z:ℂ=>coeffScale d n σ c*z) ''littleFill R.L=H ''filledJuliaSet d y∧
        H ''filledJuliaSet d y⊆V:=by
  obtain ⟨hY,hCl,W,R,hRU,hRV,hMc,hSep,hLink,J,γ,hJ,hJ0,hMap,O,hO,hKO,hJC,hAE⟩:=hΓ
  let α:=coeffScale d n σ c
  let S:ℂ≃ₜℂ:=Homeomorph.mulLeft₀ α W.scale
  let H:ℂ≃ₜℂ:=J.symm.trans S
  have hS0:S 0=0:=by change α*0=0;ring
  obtain ⟨γI,hI,hIAE⟩:=actual_inverse_hybrid_AE_full_core hJ hMap hAE
  obtain ⟨γS,hS,_⟩:=actual_affine_QC_one W.scale 0
  have hSQC:IsQCAnalytic S γS:=by simpa only[add_zero] using! hS
  obtain ⟨β,hH⟩:=qc_comp hSQC hI
  have hHQC:IsQCAnalytic H β:=hH
  have hI0:J.symm 0=0:=J.injective (by rw[J.apply_symm_apply,hJ0])
  have hH0:H 0=0:=by change S (J.symm 0)=0;rw[hI0,hS0]
  have hHAE:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z:=by
    filter_upwards[hIAE] with z hz he
    exact (show DifferentiableAt ℂ (fun w:ℂ=>α*w) (J.symm z) by fun_prop).comp z (hz he)
  let Kn:=S ''littleFill R.L
  have hHMap:H ''filledJuliaSet d y=Kn:=by
    change (S∘J.symm) ''filledJuliaSet d y=S ''littleFill R.L
    rw [Set.image_comp,←hMap]
    have hE : J.symm '' (J '' littleFill R.L) = littleFill R.L := by rw [image_image];simp
    rw [hE]
  have hKnQ:Kn⊆X.Q:=by
    rintro _ ⟨z,hz,rfl⟩
    have hzU:z∈W.source.E:=hRU ▸ littleFill_subset_U R.L hz
    exact X.WQ (W.trap z hzU)
  let N:=S ''O∩X.Q
  have hN:IsOpen N:=(S.isOpenMap _ hO).inter X.Qopen
  have hKN:Kn⊆N:=subset_inter (image_mono hKO) hKnQ
  have hConj:EqOn (normalizedReturn d (n+1) (coeffScale d n σ) c)
      (conjugateIter d y H) N:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hz.1
    have hDiv:S w/α=w:=by change α*w/α=w;exact mul_div_cancel_left₀ w (show α ≠ 0 from W.scale)
    have hHs:H.symm (S w)=J w:=by simp[H,Homeomorph.symm_trans_apply]
    rw[conjugateIter,hHs]
    change α*((criticalIter d c)^[n+1]) (S w/α)=S (J.symm (criticalIter d y (J w)))
    rw[hDiv,←hJC w hw,J.symm_apply_apply]
    rfl
  obtain ⟨t,ht,ht1,hRoom⟩:=GeneralMultibrot.ActualPrimitiveSharedCoreNestedCap.actual_positive_mated_cap_inside_core_neighborhood hd hy H hN
    (hHMap.symm ▸ hKN) (E:=1) zero_lt_one
  let V:=cap d y H (t/2)
  obtain ⟨hV,hVs,hVb,hVcomp,hVcl,hVzero⟩:=actual_mated_open_cap hd hy H (half_pos ht)
  have hV0:(0:ℂ)∈V:=by rw[hH0] at hVzero;exact hVzero
  have hVN:closure V⊆N:=by
    apply subset_trans _ hRoom
    apply closure_mono
    intro z hz
    exact (show matedGreen d y H z < t/2 from hz).trans (half_lt_self ht)
  have hCap:cap d y H (t/4)⊆V:=fun z hz=>(show matedGreen d y H z < t/4 from hz).trans (by linarith only [ht] : t/4 < t/2)
  have hKV:H ''filledJuliaSet d y⊆V:=by
    rintro _ ⟨z,hz,rfl⟩
    change greenPotential d y (H.symm (H z))<t/2
    rw[H.symm_apply_apply,greenPotential_zero_of_mem_filled hd hz]
    exact half_pos ht
  exact ⟨W.scale,H,β,hHQC,hH0,hHAE,V,hV,hVb,hV0,hVN.trans inter_subset_right,t/4,
    by positivity,hCap,hConj.mono hVN,R,hMc,hHMap.symm,hKV⟩
end GeneralMultibrot.ActualPrimitiveEligibleNormalizedHybridRoomFull
