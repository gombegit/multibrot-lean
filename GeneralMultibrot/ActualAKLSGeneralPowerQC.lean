/- The genuine normalized degree-d power lift preserves the
actual maximal quasiconformal distortion bound. Local holomorphic
coordinate changes give regularity comparisons, while the exact
Wirtinger chain rule gives the sharper common AE coefficient.
The MRMT local-to-global theorem upgrades this to actual global QC. -/
module
public import GeneralMultibrot.ActualAKLSGeneralPowerLift
public import GeneralMultibrot.ActualAKLSQCOffPoint

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.ActualAKLSPowerTopologicalLift
open scoped ComplexConjugate
open GeneralMultibrot.ActualAKLSGeneralPowerLift GeneralMultibrot.ActualAKLSQCOffPoint
namespace GeneralMultibrot.ActualAKLSGeneralPowerQC
set_option maxHeartbeats 5000000

lemma local_comparisons_off_zero_ae_differentiable {J:ℂ→ℂ}
    (hLocal:∀z:ℂ,z ≠ 0 →∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic g b∧g=ᶠ[𝓝 z]J):
    ∀ᵐ z:ℂ,DifferentiableAt ℝ J z:=by
  rw [ae_iff]
  let S:={z:ℂ|¬DifferentiableAt ℝ J z}
  have hN:volume (S∩({0}:Set ℂ)ᶜ)=0:=by
    apply measure_null_of_locally_null
    intro z hz
    obtain ⟨g,b,hg,hEq⟩:=hLocal z hz.2
    obtain ⟨O,hO,hOo,hzO⟩:=_root_.mem_nhds_iff.mp hEq
    refine ⟨(S∩({0}:Set ℂ)ᶜ)∩O,
      inter_mem_nhdsWithin _ (hOo.mem_nhds hzO),?_⟩
    refine measure_mono_null ?_ (ae_iff.mp hg.ae_differentiableAt)
    intro w hw hg'
    have hLoc:g=ᶠ[𝓝 w]J:=Filter.eventually_of_mem (hOo.mem_nhds hw.2) hO
    exact hw.1.1 (hg'.congr_of_eventuallyEq hLoc.symm)
  change volume S=0
  apply measure_mono_null (t:=S∩({0}:Set ℂ)ᶜ∪{0})
  · intro z hz
    by_cases h:z=0
    · exact Or.inr h
    · exact Or.inl ⟨hz,h⟩
  · exact measure_union_null hN (measure_singleton 0)

theorem actual_general_power_qc_lift {d:ℕ}(hd:2 ≤ d){H:ℂ→ℂ}
    {b:NoWanderingDomains.BeltramiCoeff}(hH:NoWanderingDomains.IsQCAnalytic H b)
    (h0:H 0=0):
    ∃J:ℂ→ℂ,∃b':NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic J b'∧b'.K ≤ b.K∧
      J 0=0∧(∀w:ℂ,(J w)^d=H (w^d))∧
      (∀w ζ:ℂ,ζ^d=1→J (w*ζ)=J w*ζ):=by
  obtain ⟨J,hJ,hJ0,hPow,hEquiv⟩:=actual_general_power_homeomorph_lift (show 0 < d by omega) (NoWanderingDomains.SensePreserving.of_orientationPreservingHomeo hH.1) h0
  let P:=criticalIter d 0
  have hPd:ContDiff ℂ 1 P:=by unfold P criticalIter;fun_prop
  have hP(w:ℂ):P w=w^d:=by simp [P,criticalIter]
  have hPd'(w:ℂ):deriv P w=(d:ℂ)*w^(d-1):=(hasDerivAt_criticalIter d 0 w).deriv
  have hPne(w:ℂ)(hw:w ≠ 0):deriv P w ≠ 0:=by
    rw [hPd']
    exact mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (pow_ne_zero _ hw)

  have hJne(w:ℂ)(hw:w ≠ 0):J w ≠ 0:=fun h=>hw (hJ.injective (h.trans hJ0.symm))
  have hEq:P∘J=H∘P:=by funext w;simp only [Function.comp_apply,hP,hPow]
  have hLocal:∀z:ℂ,z ≠ 0 → ∃g:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic g bG∧g=ᶠ[𝓝 z]J:=by
    intro z hz
    obtain ⟨F₁,b₁,hF₁,hF₁e⟩:=qc_extend_holomorphic_germ hPd (hPne z hz)
    obtain ⟨F₂,b₂,hF₂,hF₂e⟩:=qc_extend_holomorphic_germ hPd (hPne (J z) (hJne z hz))
    let e₂:=hF₂.1.1.homeomorph F₂
    obtain ⟨bi,hi⟩:=hF₂.inverse_isQCAnalytic
    have hi':NoWanderingDomains.IsQCAnalytic e₂.symm bi:=hi
    obtain ⟨bH₁,hH₁⟩:=qc_comp hH hF₁
    obtain ⟨bG,hG⟩:=qc_comp hi' hH₁
    let G:=e₂.symm∘H∘F₁
    have hG':NoWanderingDomains.IsQCAnalytic G bG:=hG
    refine ⟨G,bG,hG',?_⟩
    have hNear:F₂∘J=ᶠ[𝓝 z]P∘J:=hF₂e.comp_tendsto hJ.continuous.continuousAt
    filter_upwards [hF₁e,hNear] with w hw₁ hw₂
    apply e₂.injective
    change e₂ (e₂.symm (H (F₁ w)))=e₂ (J w)
    rw [e₂.apply_symm_apply,hw₁]
    change H (P w)=F₂ (J w)
    exact (congrFun hEq w).symm.trans hw₂.symm
  have hJae:=local_comparisons_off_zero_ae_differentiable hLocal
  have hHae:=local_qc_ae_ratio hH b.one_le_K le_rfl
  have hHaeP:∀ᵐ z:ℂ,DifferentiableAt ℝ H (P z)∧dz H (P z) ≠ 0∧
      ‖dzbar H (P z)/dz H (P z)‖ ≤ (b.K-1)/(b.K+1):=
    ae_criticalIter d (by omega) 0 hHae
  have hOff:∀ᵐ z:ℂ,z ≠ 0:=measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  let k:ℝ:=(b.K-1)/(b.K+1)
  have hk:0 ≤ k:=div_nonneg (by linarith[b.one_le_K]) (by linarith[b.one_le_K])
  have hAE:∀ᵐ z:ℂ,DifferentiableAt ℝ J z∧dz J z ≠ 0∧‖dzbar J z/dz J z‖ ≤ k:=by
    filter_upwards [hJae,hHaeP,hOff] with z hz hHP hn
    have h₁:deriv P z ≠ 0:=hPne z hn
    have h₂:deriv P (J z) ≠ 0:=hPne _ (hJne z hn)
    have hHolz: DifferentiableAt ℂ P z:=hPd.differentiable (by norm_num) z
    have hHolJ: DifferentiableAt ℂ P (J z):=hPd.differentiable (by norm_num) _
    obtain ⟨e₁,e₂⟩:=wirtinger_comp (F:=P) (G:=J) (hHolJ.restrictScalars ℝ) hz
    obtain ⟨e₃,e₄⟩:=wirtinger_comp (F:=H) (G:=P) hHP.1 (hHolz.restrictScalars ℝ)
    rw [dz_eq_deriv_of_differentiableAt_complex hHolJ,dzbar_eq_zero_of_differentiableAt_complex hHolJ,
      zero_mul,add_zero] at e₁ e₂
    simp only [dz_eq_deriv_of_differentiableAt_complex hHolz,dzbar_eq_zero_of_differentiableAt_complex hHolz,
      map_zero,mul_zero,zero_add,add_zero] at e₃ e₄
    change dz (P∘J) z=_ at e₁
    change dzbar (P∘J) z=_ at e₂
    rw [hEq] at e₁ e₂
    have heq₁:deriv P (J z)*dz J z=dz H (P z)*deriv P z:=e₁.symm.trans e₃
    have heq₂:deriv P (J z)*dzbar J z=dzbar H (P z)*conj (deriv P z):=e₂.symm.trans e₄
    have hDz:dz J z ≠ 0:=by
      intro h
      rw [h,mul_zero] at heq₁
      exact mul_ne_zero hHP.2.1 h₁ heq₁.symm
    have hEqNorm₁:=congrArg norm heq₁
    have hEqNorm₂:=congrArg norm heq₂
    rw [norm_mul,norm_mul] at hEqNorm₁
    rw [norm_mul,norm_mul,norm_conj] at hEqNorm₂
    have hHbound:‖dzbar H (P z)‖ ≤ k*‖dz H (P z)‖:=by
      have hh:=hHP.2.2
      rw [norm_div] at hh
      exact (div_le_iff₀ (norm_pos_iff.2 hHP.2.1)).1 hh
    have hJbound:‖dzbar J z‖ ≤ k*‖dz J z‖:=by
      apply le_of_mul_le_mul_left _ (norm_pos_iff.2 h₂)
      calc
        _=‖dzbar H (P z)‖*‖deriv P z‖:=hEqNorm₂
        _ ≤ (k*‖dz H (P z)‖)*‖deriv P z‖:=mul_le_mul_of_nonneg_right hHbound (norm_nonneg _)
        _=‖deriv P (J z)‖*(k*‖dz J z‖):=by calc
          _=k*(‖dz H (P z)‖*‖deriv P z‖):=by ring
          _=k*(‖deriv P (J z)‖*‖dz J z‖):=by rw [hEqNorm₁]
          _=_:=by ring
    refine ⟨hz,hDz,?_⟩
    rw [norm_div,div_le_iff₀ (norm_pos_iff.2 hDz)]
    exact hJbound
  obtain ⟨b',hb',hbK⟩:=actual_qc_of_local_comparisons_off_point_ae_ratio hJ (x₀:=0) b.one_le_K hAE hLocal
  exact ⟨J,b',hb',hbK,hJ0,hPow,hEquiv⟩

end GeneralMultibrot.ActualAKLSGeneralPowerQC
