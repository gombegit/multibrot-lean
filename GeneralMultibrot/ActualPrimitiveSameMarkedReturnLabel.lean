/- Two genuine fixed connected model labels for the same physical
return on one bounded open domain have the same exact physical
survivor; their normalized coefficients differ only by a finite
(d−1)-root rotation. No external ray marking or hyperbolicity
assumption is needed for this finite ambiguity. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveSameMarkedReturnCore
public import GeneralMultibrot.ActualPrimitiveConnectedHybridUniqueness
public import GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualPrimitiveSameMarkedReturnCore
open GeneralMultibrot.ActualPrimitiveConnectedHybridUniqueness
open GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveSameMarkedReturnLabel
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_same_marked_return_label_rotation
    {d:ℕ}(hd:2≤d){a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (ha0:a≠0)
    {g:ℂ→ℂ}{H₁ H₂:ℂ≃ₜℂ}{β₁ β₂:BeltramiCoeff}
    (hH₁:IsQCAnalytic H₁ β₁)(hH₂:IsQCAnalytic H₂ β₂)
    (hH₁0:H₁ 0=0)(hH₂0:H₂ 0=0)
    (hHy₁:∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ H₁ z)
    (hHy₂:∀ᵐ z:ℂ,z∈filledJuliaSet d b→DifferentiableAt ℂ H₂ z)
    {W:Set ℂ}(hWo:IsOpen W)(hWb:Bornology.IsBounded W)
    (hK₁:H₁ ''filledJuliaSet d a⊆W)(hK₂:H₂ ''filledJuliaSet d b⊆W)
    (hConj₁:∀z,H₁ z∈W→ g (H₁ z)=H₁ (criticalIter d a z))
    (hConj₂:∀z,H₂ z∈W→ g (H₂ z)=H₂ (criticalIter d b z)):
    ∃«λ»:ℂ,«λ»^(d-1)=1∧b=«λ»*a:=by
  have hSame:H₁ ''filledJuliaSet d a=H₂ ''filledJuliaSet d b:=
    (actual_marked_core_eq_survivor hd hWb hK₁ hConj₁).trans
      (actual_marked_core_eq_survivor hd hWb hK₂ hConj₂).symm
  let K₁:=filledJuliaSet d a
  let K₂:=filledJuliaSet d b
  let J:=H₁.trans H₂.symm
  have hH₁e:hH₁.1.1.homeomorph (⇑H₁)=H₁:=
    Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γ₁,hI₁⟩:=hH₁.inverse_isQCAnalytic
  rw[hH₁e] at hI₁
  have hH₂e:hH₂.1.1.homeomorph (⇑H₂)=H₂:=
    Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γ₂,hI₂⟩:=hH₂.inverse_isQCAnalytic
  rw[hH₂e] at hI₂
  obtain ⟨βJ,hJ⟩:=qc_comp hI₂ hH₁
  have hIdQC:∃β:BeltramiCoeff,IsQCAnalytic (Homeomorph.refl ℂ) β:=by
    obtain ⟨β,hβ,_⟩:=actual_affine_K_one (a:=1) one_ne_zero 0
    refine ⟨β,?_⟩
    simpa [Function.id_def] using hβ
  obtain ⟨βid,hβid⟩:=hIdQC
  have hI₂hy:∀ᵐ z:ℂ,z∈H₂ '' K₂→DifferentiableAt ℂ H₂.symm z:=by
    have h:=actual_globalized_hybrid_comparison_ae hH₂ hβid hHy₂
      (Eventually.of_forall fun _ _=>differentiableAt_id)
    simpa using h
  have hInvPull:=ae_inverse_of_null_image H₁.symm
    (GeneralMultibrot.RigidityMRMT.qc_image_null hI₁) hI₂hy
  have hJhy:∀ᵐ z:ℂ,z∈K₁→DifferentiableAt ℂ J z:=by
    filter_upwards[hHy₁,hInvPull] with z hz₁ hz₂ hzK
    have hImg:H₁ z∈H₂ '' K₂:=hSame ▸ mem_image_of_mem H₁ hzK
    have hh:DifferentiableAt ℂ H₂.symm (H₁ z):=by simpa using hz₂ hImg
    exact hh.comp z (hz₁ hzK)
  have hJ0:J 0=0:=by
    change H₂.symm (H₁ 0)=0
    rw[hH₁0,←hH₂0,H₂.symm_apply_apply,hH₂0]
  let O:=H₁⁻¹'W
  have hO:IsOpen O:=hWo.preimage H₁.continuous
  have hKO:K₁⊆O:=fun z hz=>hK₁ (mem_image_of_mem H₁ hz)
  have hConj:∀z∈O,criticalIter d b (J z)=J (criticalIter d a z):=by
    intro z hz
    apply H₂.injective
    change H₂ (criticalIter d b (H₂.symm (H₁ z)))=
      H₂ (H₂.symm (H₁ (criticalIter d a z)))
    rw[H₂.apply_symm_apply,←hConj₁ z hz,
      ←hConj₂ _ (by rw[H₂.apply_symm_apply];exact hz),H₂.apply_symm_apply]
  have haK:a∈K₁:=by
    have h:=ActualCriticalPairPuzzleItinerary.criticalOrbit_in_filled_of_connected hd ha 1
    simpa only[criticalOrbit_one_of_pos (by omega:d>0)] using h
  obtain ⟨«λ»,_,hLambdaArg,hPar,_⟩:=actual_connected_hybrid_affine_on_fill hd ha hb
    hJ hJ0 haK ha0 hO hKO hConj hJhy
  exact ⟨«λ»,hLambdaArg,hPar⟩
end GeneralMultibrot.ActualPrimitiveSameMarkedReturnLabel
