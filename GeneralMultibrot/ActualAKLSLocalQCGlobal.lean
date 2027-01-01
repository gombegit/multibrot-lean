/- The real local-to-global QC theorem via the complete MRMT.
The candidate map need not have a globally established weak
gradient. Its local analytic-QC comparisons give a measurable
coefficient a.e.; straighten it on the whole plane, and use
actual local weak Cauchy-Riemann to see the quotient is entire
affine. This avoids any unproved patching theorem. -/
module
public import GeneralMultibrot.ActualUniformGRTubingQC

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.RigidityWeyl GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualAKLSLocalQCGlobal
set_option maxHeartbeats 4000000

lemma normInf_bound_of_K_le {b:NoWanderingDomains.BeltramiCoeff}{K:ℝ}
    (hK:1 ≤ K)(hb:b.K ≤ K):b.normInf ≤ (K-1)/(K+1):=by
  rw [NoWanderingDomains.BeltramiCoeff.K,div_le_iff₀ (sub_pos.mpr b.normInf_lt_one)] at hb
  apply (le_div_iff₀ (by linarith:0 < K+1)).2
  nlinarith

lemma local_qc_ae_ratio {g:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hg:NoWanderingDomains.IsQCAnalytic g b){K:ℝ}(hK:1 ≤ K)(hGK:b.K ≤ K):
    ∀ᵐ z:ℂ,DifferentiableAt ℝ g z∧dz g z ≠ 0∧
      ‖dzbar g z/dz g z‖ ≤ (K-1)/(K+1):=by
  filter_upwards [hg.ae_differentiableAt,hg.1.2,hg.2.2,
    GeneralMultibrot.RigidityMRMT.ae_norm_le_normInf b] with z hd hdet he hn
  have hne:dz g z ≠ 0:=by
    intro h0
    have hh:=NoWanderingDomains.det_fderiv_eq_wirtinger g z
    change (fderiv ℝ g z).det=‖dz g z‖^2-‖dzbar g z‖^2 at hh
    rw [h0,norm_zero,zero_pow (by norm_num:2 ≠ 0),zero_sub] at hh
    linarith [sq_nonneg ‖dzbar g z‖]
  refine ⟨hd,hne,?_⟩
  change dzbar g z=b.μ z*dz g z at he
  rw [he,mul_div_cancel_right₀ _ hne]
  exact hn.trans (normInf_bound_of_K_le hK hGK)

/-- The AE derivative and distortion survive from the actual local
QC charts, using the countable local-null measure theorem. -/
theorem actual_local_qc_ae_ratio {H:ℂ→ℂ}{K:ℝ}(hK:1 ≤ K)
    (hLocal:∀z:ℂ,∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic g b∧b.K ≤ K∧g=ᶠ[𝓝 z]H):
    ∀ᵐ z:ℂ,DifferentiableAt ℝ H z∧dz H z ≠ 0∧
      ‖dzbar H z/dz H z‖ ≤ (K-1)/(K+1):=by
  let P(z:ℂ):Prop:=DifferentiableAt ℝ H z∧dz H z ≠ 0∧
    ‖dzbar H z/dz H z‖ ≤ (K-1)/(K+1)
  change ∀ᵐ z:ℂ,P z
  rw [ae_iff]
  let S:={z:ℂ|¬P z}
  apply measure_null_of_locally_null S
  intro z hz
  obtain ⟨g,b,hg,hb,hEq⟩:=hLocal z
  obtain ⟨O,hOeq,hOo,hzO⟩:=_root_.mem_nhds_iff.mp hEq
  refine ⟨S∩O,inter_mem_nhdsWithin S (hOo.mem_nhds hzO),?_⟩
  have hGood:=local_qc_ae_ratio hg hK hb
  refine measure_mono_null ?_ (ae_iff.mp hGood)
  intro w hw h
  have hLoc:g=ᶠ[𝓝 w]H:=Filter.eventually_of_mem (hOo.mem_nhds hw.2) hOeq
  have hd:fderiv ℝ g w=fderiv ℝ H w:=hLoc.fderiv_eq
  have hdz:dz g w=dz H w:=by unfold dz;rw [hd]
  have hdb:dzbar g w=dzbar H w:=by unfold dzbar;rw [hd]
  exact hw.1 ⟨h.1.congr_of_eventuallyEq hLoc.symm,hdz ▸ h.2.1,
    by rw [←hdz,←hdb];exact h.2.2⟩

/-- Local analytic QC comparisons having one bound imply the actual
global homeomorphism is QC with that SAME bound. -/
theorem actual_qc_of_local_comparisons_ae_ratio {H:ℂ→ℂ}
    (hH:IsHomeomorph H){K:ℝ}(hK:1 ≤ K)
    (hae:∀ᵐ z:ℂ,DifferentiableAt ℝ H z∧dz H z ≠ 0∧
      ‖dzbar H z/dz H z‖ ≤ (K-1)/(K+1))
    (hLocal:∀z:ℂ,∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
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
  have hJhol:Differentiable ℂ J:=by
    intro w
    obtain ⟨g,bG,hG,hEq⟩:=hLocal (E.symm w)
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

/-- Uniformly controlled comparison maps imply the genuine
global map has the same analytic QC bound. -/
theorem actual_qc_of_local_global_comparisons {H:ℂ→ℂ}
    (hH:IsHomeomorph H){K:ℝ}(hK:1 ≤ K)
    (hLocal:∀z:ℂ,∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic g b∧b.K ≤ K∧g=ᶠ[𝓝 z]H):
    ∃b:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic H b∧b.K ≤ K:=by
  apply actual_qc_of_local_comparisons_ae_ratio hH hK (actual_local_qc_ae_ratio hK hLocal)
  intro z
  obtain ⟨g,b,hg,_,he⟩:=hLocal z
  exact ⟨g,b,hg,he⟩

end GeneralMultibrot.ActualAKLSLocalQCGlobal
