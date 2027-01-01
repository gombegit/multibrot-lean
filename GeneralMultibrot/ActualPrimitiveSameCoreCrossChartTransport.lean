/- Genuine same-model physical charts with the SAME core and the
same base return. A fixed hybrid centralizer between the two charts
transports a moving own-label leaf from the larger output cap to
the smaller cap. The model is not changed or independently marked.
SOURCE ONLY. -/
module
public import GeneralMultibrot.CompactFilter
public import GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
public import GeneralMultibrot.ActualPrimitiveBanachSlice
public import GeneralMultibrot.ActualAKLSQCLocalDistortion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualPrimitiveMatingJointLimits GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveSameCoreCrossChartTransport
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_same_core_cross_chart_transport
    {d:ℕ}{y:ℂ}{H₁ H₂:ℂ≃ₜℂ}{β₁ β₂:BeltramiCoeff}
    (hH₁:IsQCAnalytic H₁ β₁)(hH₂:IsQCAnalytic H₂ β₂)
    (hH₁0:H₁ 0=0)(hH₂0:H₂ 0=0)
    (hAE₁:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₁ z)
    (hAE₂:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₂ z)
    (hCore:H₁ ''filledJuliaSet d y=H₂ ''filledJuliaSet d y)
    {O W₁ W₂:Set ℂ}(hO:IsOpen O)(hW₂:IsCompact (closure W₂))
    (hWO:closure W₂⊆O)(hWW:W₂⊆W₁)
    (hBase:EqOn (conjugateIter d y H₁) (conjugateIter d y H₂) O)
    {X:Set ℂ}{q:ℕ→Tan d X}
    {J:ℕ→ℂ≃ₜℂ}{βJ:ℕ→BeltramiCoeff}
    (hJ:∀j,IsQCAnalytic (J j) (βJ j))(hJ0:∀j,J j 0=0)
    (hJAE:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J j) z)
    (hJJ:∀z,Joint (fun j=>⇑(J j)) H₁ z)
    (hJI:∀z,Joint (fun j=>⇑((J j).symm)) H₁.symm z)
    (hConj:∀j z,J j z∈W₁→fn (q j) (J j z)=J j (criticalIter d y z)):
    ∃I:ℕ→ℂ≃ₜℂ,∃βI:ℕ→BeltramiCoeff,
      (∀j,IsQCAnalytic (I j) (βI j))∧(∀j,I j 0=0)∧
      (∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (I j) z)∧
      (∀z,Joint (fun j=>⇑(I j)) H₂ z)∧
      (∀z,Joint (fun j=>⇑((I j).symm)) H₂.symm z)∧
      (∀ᶠ j in atTop,∀z,I j z∈W₂→fn (q j) (I j z)=I j (criticalIter d y z)):=by
  let K:=filledJuliaSet d y
  let S:ℂ≃ₜℂ:=H₂.trans H₁.symm
  let I(j:ℕ):ℂ≃ₜℂ:=S.trans (J j)
  obtain ⟨γ₁,hI₁,hI₁AE⟩:=actual_inverse_hybrid_AE_full_core hH₁ rfl hAE₁
  obtain ⟨γS,hSQC⟩:=qc_comp hI₁ hH₂
  have hS0:S 0=0:=by
    change H₁.symm (H₂ 0)=0
    rw[hH₂0,←hH₁0,H₁.symm_apply_apply,hH₁0]
  have hSM:MapsTo S K K:=by
    intro z hz
    obtain ⟨w,hw,he⟩:=hCore.symm ▸ mem_image_of_mem H₂ hz
    change H₁.symm (H₂ z)∈K
    rw[←he,H₁.symm_apply_apply]
    exact hw
  have hSAE:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ S z:=by
    filter_upwards[hAE₂,actual_qc_ae_pull hH₂ hI₁AE] with z h₂ h₁ hz
    have hH₂z:H₂ z∈H₁ ''K:=hCore.symm ▸ mem_image_of_mem H₂ hz
    exact (h₁ hH₂z).comp z (h₂ hz)
  have hIData(j:ℕ):∃β:BeltramiCoeff,IsQCAnalytic (I j) β:=qc_comp (f:=⇑(J j)) (g:=⇑S) (hJ j) hSQC
  choose βI hIQ using hIData
  have hI0:∀j,I j 0=0:=by intro j;change J j (S 0)=0;rw[hS0,hJ0]
  have hIAE:∀j,∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ (I j) z:=by
    intro j
    filter_upwards[hSAE,actual_qc_ae_pull hSQC (hJAE j)] with z hz hJz hzK
    exact (hJz (hSM hzK)).comp z (hz hzK)
  have hIJ:∀z,Joint (fun j=>⇑(I j)) H₂ z:=by
    intro z
    have h:Joint (fun j=>J j∘S) (H₁∘S) z:=
      (hJJ (S z)).at tendsto_fst (S.continuous.continuousAt.tendsto.comp tendsto_snd)
    simpa[I,S,Function.comp_def,Joint] using h
  have hII:∀z,Joint (fun j=>⇑((I j).symm)) H₂.symm z:=by
    intro z
    have h:=S.symm.continuous.continuousAt.tendsto.comp (hJI z)
    simpa[I,S,Function.comp_def,Joint] using h
  have hComm:∀z,H₂ z∈O→S (criticalIter d y z)=criticalIter d y (S z):=by
    intro z hz
    apply H₁.injective
    have h:=hBase hz
    change H₁ (criticalIter d y (H₁.symm (H₂ z)))=
      H₂ (criticalIter d y (H₂.symm (H₂ z))) at h
    rw[H₂.symm_apply_apply] at h
    change H₁ (H₁.symm (H₂ (criticalIter d y z)))=
      H₁ (criticalIter d y (H₁.symm (H₂ z)))
    rw[H₁.apply_symm_apply]
    exact h.symm
  have hLocal:∀ᶠ j in atTop,∀z∈closure W₂,H₂ ((I j).symm z)∈O:=by
    apply GeneralMultibrot.eventually_forall_on_compact hW₂
    intro z hz
    have hT:=H₂.continuous.continuousAt.tendsto.comp (hII z)
    rw[H₂.apply_symm_apply] at hT
    exact hT.eventually_mem (hO.mem_nhds (hWO hz))
  refine ⟨I,βI,hIQ,hI0,hIAE,hIJ,hII,?_⟩
  filter_upwards[hLocal] with j hj z hz
  have hzO:H₂ z∈O:=by simpa using hj (I j z) (subset_closure hz)
  have hCons:=hConj j (S z) (hWW hz)
  change fn (q j) (J j (S z))=J j (S (criticalIter d y z))
  rw[hComm z hzO]
  exact hCons

end GeneralMultibrot.ActualPrimitiveSameCoreCrossChartTransport
