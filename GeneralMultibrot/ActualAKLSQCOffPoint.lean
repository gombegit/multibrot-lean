/- Actual local-global QC theorem permitting one isolated point
at which no QC comparison germ is available. The MRMT quotient
is holomorphic off the corresponding point and continuous there,
so the checked removable-singularity theorem fills the point. -/
module
public import GeneralMultibrot.ActualAKLSLocalQCGlobal
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.RigidityWeyl GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualAKLSQCOffPoint
set_option maxHeartbeats 4000000

theorem actual_qc_of_local_comparisons_off_point_ae_ratio {H:ℂ→ℂ}
    (hH:IsHomeomorph H){x₀:ℂ}{K:ℝ}(hK:1 ≤ K)
    (hae:∀ᵐ z:ℂ,DifferentiableAt ℝ H z∧dz H z ≠ 0∧
      ‖dzbar H z/dz H z‖ ≤ (K-1)/(K+1))
    (hLocal:∀z:ℂ,z ≠ x₀ → ∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic g b∧g=ᶠ[𝓝 z]H):
    ∃b:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic H b∧b.K ≤ K:=by
  let k:ℝ:=(K-1)/(K+1)
  have hk₀:0 ≤ k:=div_nonneg (by linarith) (by linarith)
  have hk₁:k < 1:=(div_lt_one (by linarith:0 < K+1)).2 (by linarith)
  let μ:ℂ→ℂ:=fun z=>dzbar H z/dz H z
  have hDz:Measurable (dz H):=by unfold dz;fun_prop (disch := exact measurable_fderiv_apply_const ℝ H _)
  have hDb:Measurable (dzbar H):=by unfold dzbar;fun_prop (disch := exact measurable_fderiv_apply_const ℝ H _)
  have hμ:Measurable μ:=hDb.div hDz
  have hμK:∀ᵐ z:ℂ,‖μ z‖ ≤ k:=hae.mono fun _ hz=>hz.2.2
  obtain ⟨b,hb⟩:=GeneralMultibrot.RigidityMRMT.exists_beltramiCoeff hμ hk₁ hμK
  have hbk:b.normInf ≤ k:=normInf_le_of_ae hk₀ (hb.symm ▸ hμK)
  have hbK:b.K ≤ K:=K_le_of_normInf hK hbk
  obtain ⟨e,he⟩:=NoWanderingDomains.mrmt_exists b
  let E:=he.1.1.homeomorph e
  have hEeq:⇑E=e:=by funext z;exact IsHomeomorph.homeomorph_apply _ _ _
  have hE:NoWanderingDomains.IsQCAnalytic E b:=hEeq.symm ▸ he
  have hμEq:∀ᵐ z:ℂ,DifferentiableAt ℝ H z∧dzbar H z=b.μ z*dz H z:=by
    filter_upwards [hae] with z hz
    refine ⟨hz.1,?_⟩
    rw [hb]
    change dzbar H z=(dzbar H z/dz H z)*dz H z
    exact (div_mul_cancel₀ _ hz.2.1).symm
  let J:=H∘E.symm
  have hJa:∀ᵐ w:ℂ,DifferentiableAt ℂ J w:=by
    apply ae_complex_differentiable_quotient (GeneralMultibrot.RigidityMRMT.qc_image_null hE)
    filter_upwards [hμEq,GeneralMultibrot.RigidityMRMT.qc_good_differential hE] with z hH' hE'
    exact ⟨hH'.1,hE'.1,hE'.2.1,hE'.2.2.1,hE'.2.2.2.1,hH'.2,hE'.2.2.2.2⟩
  have hEhomeo:hE.1.1.homeomorph (⇑E)=E:=by
    ext z;exact IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨bI,hI⟩:=hE.inverse_isQCAnalytic
  rw [hEhomeo] at hI
  have hJholOff:∀w:ℂ,w ≠ E x₀ → DifferentiableAt ℂ J w:=by
    intro w hw
    have hSymm:E.symm w ≠ x₀:=fun e=>hw (by rw [←e,E.apply_symm_apply])
    obtain ⟨g,bG,hG,hEq⟩:=hLocal (E.symm w) hSymm
    obtain ⟨bL,hL⟩:=qc_comp hG hI
    let L:=g∘E.symm
    have hL':NoWanderingDomains.IsQCAnalytic L bL:=hL
    have hEq':L=ᶠ[𝓝 w]J:=hEq.comp_tendsto E.symm.continuous.continuousAt
    obtain ⟨O,hOeq,hOo,hwO⟩:=_root_.mem_nhds_iff.mp hEq'
    have hWeak:WeakActualGradientOn L O:=by
      intro φ hφ hcs hsub v
      exact qc_weakActualGradient hL' φ hφ hcs (subset_univ _) v
    have hAE:∀ᵐ z:ℂ,z∈O→DifferentiableAt ℂ L z:=by
      filter_upwards [hJa] with z hz hzO
      exact hz.congr_of_eventuallyEq (Filter.eventually_of_mem (hOo.mem_nhds hzO) hOeq)
    have hh:=holomorphicOn_of_weakGradient_ae_complex hOo hL'.1.1.continuous.continuousOn hWeak hAE
    exact (hh.differentiableAt (hOo.mem_nhds hwO)).congr_of_eventuallyEq hEq'.symm
  have hJhol:Differentiable ℂ J:=by
    intro w
    by_cases hw:w=E x₀
    · subst w
      apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (hH.continuous.comp E.symm.continuous).continuousAt).differentiableAt
      filter_upwards [self_mem_nhdsWithin (s:=({E x₀}:Set ℂ)ᶜ) (a:=E x₀)] with z hz
      exact hJholOff z hz
    · exact hJholOff w hw
  obtain ⟨a,c,ha,hAff⟩:=NoWanderingDomains.eq_affine_of_differentiable_of_injective hJhol
    (hH.injective.comp E.symm.injective)
  let A:ℂ→ℂ:=fun w=>a*w+c
  have hHE:H=A∘E:=by
    funext z
    have hh:=congrFun hAff (E z)
    simpa only [J,A,Function.comp_apply,E.symm_apply_apply] using hh
  obtain ⟨bA,hA⟩:=qc_affine ha c
  have hAM:∀ᵐ z:ℂ,‖bA.μ z‖ ≤ 0:=by
    filter_upwards [hA.2.2] with z hz
    have hd:HasDerivAt A a z:=by simpa [A] using ((hasDerivAt_id' z).const_mul a).add_const c
    change dzbar A z=bA.μ z*dz A z at hz
    rw [dz_eq_deriv_of_differentiableAt_complex hd.differentiableAt,hd.deriv,
      dzbar_eq_zero_of_differentiableAt_complex hd.differentiableAt] at hz
    have h0: bA.μ z=0:=(mul_eq_zero.1 hz.symm).resolve_right ha
    simp [h0]
  have hbA:bA.K ≤ 1:=K_le_of_normInf le_rfl (by norm_num;exact normInf_le_of_ae le_rfl hAM)
  obtain ⟨b',hQc,hBK⟩:=actual_qc_comp_bound hA hE
  refine ⟨b',hHE.symm ▸ hQc, hBK.trans ?_⟩
  calc
    _ ≤ 1*b.K:=mul_le_mul_of_nonneg_right hbA (by linarith [b.one_le_K])
    _ ≤ K:=by simpa using hbK


end GeneralMultibrot.ActualAKLSQCOffPoint
