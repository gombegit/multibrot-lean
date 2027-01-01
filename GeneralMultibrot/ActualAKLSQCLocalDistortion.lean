/- Actual local (not globally maximal) Wirtinger distortion
controls each outer holomorphic part of the favorite lift.
This allows arbitrary exterior distortion in an individual
comparison map without compounding the next interior constant. -/
module
public import GeneralMultibrot.ActualAKLSPowerQCLift

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ComplexConjugate
open GeneralMultibrot GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualAKLSQCLocalDistortion
set_option maxHeartbeats 3200000

def ratio (H:ℂ→ℂ)(z:ℂ):ℝ:=‖dzbar H z/dz H z‖

def DiskDistortion (H:ℂ→ℂ)(K:ℝ):Prop:=
  ∀ᵐ z:ℂ,z∈ball (0:ℂ) 1 → ratio H z ≤ (K-1)/(K+1)

lemma actual_qc_ae_pull {H:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b){P:ℂ→Prop}(h:∀ᵐ z:ℂ,P z):
    ∀ᵐ z:ℂ,P (H z):=by
  let E:=hH.1.1.homeomorph H
  obtain ⟨bi,hI⟩:=hH.inverse_isQCAnalytic
  have hh:=ae_inverse_of_null_image E.symm (GeneralMultibrot.RigidityMRMT.qc_image_null hI) h
  exact hh.mono fun z hz=>by simpa only [Homeomorph.symm_symm, E,IsHomeomorph.homeomorph_apply] using hz

lemma actual_qc_inversion_K {H:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b):
    ∃ bi:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (⇑(hH.1.1.homeomorph H).symm) bi∧bi.K ≤ b.K:=by
  obtain ⟨bi,hbi,hI⟩:=hH.inverse_isQCAnalytic'
  exact ⟨bi,hI,K_le_of_normInf b.one_le_K (hbi.trans (normInf_bound_of_K_le b.one_le_K le_rfl))⟩

/-- The true power equation preserves the local distortion ratio
a.e., not merely its global upper norm. -/
theorem actual_power_lift_pointwise_ratio {d:ℕ}(hd:2 ≤ d)
    {H J:ℂ→ℂ}{b b':NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b)(hJ:NoWanderingDomains.IsQCAnalytic J b')
    (h0:J 0=0)(hEq:∀w:ℂ,(J w)^d=H (w^d)):
    ∀ᵐ z:ℂ,ratio J z=ratio H (z^d):=by
  let P:=criticalIter d 0
  have hPd:ContDiff ℂ 1 P:=by unfold P criticalIter;fun_prop
  have hP(w:ℂ):P w=w^d:=by simp [P,criticalIter]
  have hPd'(w:ℂ):deriv P w=(d:ℂ)*w^(d-1):=(hasDerivAt_criticalIter d 0 w).deriv
  have hPne(w:ℂ)(hw:w ≠ 0):deriv P w ≠ 0:=by
    rw [hPd']
    exact mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (pow_ne_zero _ hw)
  have hJne(w:ℂ)(hw:w ≠ 0):J w ≠ 0:=fun h=>hw (hJ.1.1.injective (h.trans h0.symm))
  have hEqP:P∘J=H∘P:=by funext w;simp only [Function.comp_apply,hP,hEq]
  have hJae:=local_qc_ae_ratio hJ b'.one_le_K le_rfl
  have hHAE:=local_qc_ae_ratio hH b.one_le_K le_rfl
  have hHae:∀ᵐ z:ℂ,DifferentiableAt ℝ H (P z)∧dz H (P z) ≠ 0∧
      ratio H (P z) ≤ (b.K-1)/(b.K+1):=ae_criticalIter d (by omega) 0 hHAE
  have hOff:∀ᵐ z:ℂ,z ≠ 0:=measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  filter_upwards [hJae,hHae,hOff] with z hj hh hz
  have h₁:deriv P z ≠ 0:=hPne z hz
  have h₂:deriv P (J z) ≠ 0:=hPne _ (hJne z hz)
  have hHolz:DifferentiableAt ℂ P z:=hPd.differentiable (by norm_num) z
  have hHolJ:DifferentiableAt ℂ P (J z):=hPd.differentiable (by norm_num) _
  obtain ⟨e₁,e₂⟩:=wirtinger_comp (F:=P) (G:=J) (hHolJ.restrictScalars ℝ) hj.1
  obtain ⟨e₃,e₄⟩:=wirtinger_comp (F:=H) (G:=P) hh.1 (hHolz.restrictScalars ℝ)
  simp only [dz_eq_deriv_of_differentiableAt_complex hHolJ,dzbar_eq_zero_of_differentiableAt_complex hHolJ,
    zero_mul,add_zero] at e₁ e₂
  simp only [dz_eq_deriv_of_differentiableAt_complex hHolz,dzbar_eq_zero_of_differentiableAt_complex hHolz,
    map_zero,mul_zero,zero_add,add_zero] at e₃ e₄
  change dz (P∘J) z=_ at e₁
  change dzbar (P∘J) z=_ at e₂
  rw [hEqP] at e₁ e₂
  have heq₁:deriv P (J z)*dz J z=dz H (P z)*deriv P z:=e₁.symm.trans e₃
  have heq₂:deriv P (J z)*dzbar J z=dzbar H (P z)*conj (deriv P z):=e₂.symm.trans e₄
  have hNorm₁:=congrArg norm heq₁
  have hNorm₂:=congrArg norm heq₂
  rw [norm_mul,norm_mul] at hNorm₁
  rw [norm_mul,norm_mul,norm_conj] at hNorm₂
  change ratio J z=ratio H (z^d)
  rw [←hP,ratio,ratio,norm_div,norm_div,div_eq_div_iff (norm_ne_zero_iff.2 hj.2.1) (norm_ne_zero_iff.2 hh.2.1)]
  apply mul_left_cancel₀ (norm_ne_zero_iff.2 h₂)
  calc _=(‖deriv P (J z)‖*‖dzbar J z‖)*‖dz H (P z)‖:=by ring
       _=(‖dzbar H (P z)‖*‖deriv P z‖)*‖dz H (P z)‖:=by rw [hNorm₂]
       _=‖dzbar H (P z)‖*(‖dz H (P z)‖*‖deriv P z‖):=by ring
       _=‖dzbar H (P z)‖*(‖deriv P (J z)‖*‖dz J z‖):=by rw [hNorm₁]
       _=_:=by ring

theorem actual_power_lift_disk_distortion {d:ℕ}(hd:2 ≤ d)
    {H J:ℂ→ℂ}{b b':NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b)(hJ:NoWanderingDomains.IsQCAnalytic J b')
    (h0:J 0=0)(hEq:∀w:ℂ,(J w)^d=H (w^d)){K:ℝ}(h:DiskDistortion H K):
    DiskDistortion J K:=by
  have he:=actual_power_lift_pointwise_ratio hd hH hJ h0 hEq
  have hh:∀ᵐ z:ℂ,z^d∈ball (0:ℂ) 1 → ratio H (z^d) ≤ (K-1)/(K+1):=by
    simpa only [criticalIter,add_zero] using ae_criticalIter d (by omega:1 ≤ d) 0 h
  filter_upwards [he,hh] with z hz hH' hzD
  rw [hz]
  apply hH'
  rw [mem_ball_zero_iff,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hzD) (by omega)


/-- A genuine holomorphic pre/post-coordinate sandwich preserves
the local distortion at its middle actual map, a.e. on points where
the two coordinate germs happen to be holomorphic. -/
theorem actual_conformal_sandwich_ratio {A B G:ℂ→ℂ}
    {bA bB bG:NoWanderingDomains.BeltramiCoeff}
    (hA:NoWanderingDomains.IsQCAnalytic A bA)(hB:NoWanderingDomains.IsQCAnalytic B bB)
    (hG:NoWanderingDomains.IsQCAnalytic G bG):
    ∀ᵐ z:ℂ,DifferentiableAt ℂ A z→DifferentiableAt ℂ B (G (A z))→
      ratio (B∘G∘A) z=ratio G (A z):=by
  have hAe:=local_qc_ae_ratio hA bA.one_le_K le_rfl
  have hGe:=actual_qc_ae_pull hA (local_qc_ae_ratio hG bG.one_le_K le_rfl)
  have hBe:=actual_qc_ae_pull hA (actual_qc_ae_pull hG (local_qc_ae_ratio hB bB.one_le_K le_rfl))
  filter_upwards [hAe,hGe,hBe] with z hz hg hb hHolA hHolB
  have hAd:deriv A z≠0:=by rw [←dz_eq_deriv_of_differentiableAt_complex hHolA];exact hz.2.1
  have hBd:deriv B (G (A z))≠0:=by rw [←dz_eq_deriv_of_differentiableAt_complex hHolB];exact hb.2.1
  obtain ⟨e₁,e₂⟩:=wirtinger_comp (F:=G) (G:=A) hg.1 hz.1
  simp only [dz_eq_deriv_of_differentiableAt_complex hHolA,
    dzbar_eq_zero_of_differentiableAt_complex hHolA,map_zero,mul_zero,add_zero,zero_add] at e₁ e₂
  have hGA:DifferentiableAt ℝ (G∘A) z:=hg.1.comp z hz.1
  obtain ⟨e₃,e₄⟩:=wirtinger_comp (F:=B) (G:=G∘A) hb.1 hGA
  simp only [Function.comp_apply,dz_eq_deriv_of_differentiableAt_complex hHolB,
    dzbar_eq_zero_of_differentiableAt_complex hHolB,zero_mul,add_zero] at e₃ e₄
  change dz (B∘G∘A) z=deriv B (G (A z))*dz (G∘A) z at e₃
  change dzbar (B∘G∘A) z=deriv B (G (A z))*dzbar (G∘A) z at e₄
  change dz (G∘A) z=_ at e₁
  change dzbar (G∘A) z=_ at e₂
  rw [e₁] at e₃
  rw [e₂] at e₄
  rw [ratio,ratio,e₃,e₄,norm_div,norm_div,norm_mul,norm_mul,norm_mul,norm_mul,norm_conj]
  have hAn:‖deriv A z‖≠0:=norm_ne_zero_iff.2 hAd
  have hBn:‖deriv B (G (A z))‖≠0:=norm_ne_zero_iff.2 hBd
  have hGn:‖dz G (A z)‖≠0:=norm_ne_zero_iff.2 hg.2.1
  field_simp <;> ring

/-- Local identity of two global QC maps transports the a.e. bound
on their common neighborhood, using only actual derivatives. -/
theorem actual_ratio_eq_on_eventual_eq {H G:ℂ→ℂ}{z:ℂ}
    (he:H=ᶠ[𝓝 z]G):ratio H z=ratio G z:=by
  have hF:=he.fderiv_eq (𝕜:=ℝ)
  unfold ratio dz dzbar
  rw [hF]

end GeneralMultibrot.ActualAKLSQCLocalDistortion
