/- Exterior affine rigidity of the limiting mating at every
actual boundary model, including a model whose filled Julia set
has interior. The invariant internal coefficient is integrated
on the model and its solution is exactly identity outside K;
it need not vanish on K. This is the degree-general boundary
deformation argument used in Lyubich's mating limit. -/
module
public import GeneralMultibrot.ActualBoundaryInvariantCoefficient
public import GeneralMultibrot.RigidityLocalQC
public import GeneralMultibrot.ActualAKLSQCLocalDistortion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ComplexConjugate
open GeneralMultibrot GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityCoefficientSpread
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityWeyl
open GeneralMultibrot.ActualBoundaryInvariantCoefficient
namespace GeneralMultibrot.ActualPrimitiveMatingBoundaryAffine
set_option maxHeartbeats 3000000

theorem actual_local_conjugacy_supported_coefficient {d:ℕ}(hd:2≤d){a:ℂ}
    {D:ℂ≃ₜℂ}{β:NoWanderingDomains.BeltramiCoeff}(hD:NoWanderingDomains.IsQCAnalytic D β)
    {W:Set ℂ}(hW:IsOpen W)(hKW:D '' filledJuliaSet d a⊆W)
    (hHol:DifferentiableOn ℂ (conjugateIter d a D) W):
    ∃γ:NoWanderingDomains.BeltramiCoeff,
      (∀z∈filledJuliaSet d a,γ.μ z=β.μ z)∧
      (∀z∉filledJuliaSet d a,γ.μ z=0)∧
      (∀ᵐ z:ℂ,γ.μ (criticalIter d a z)*conj (dd d z)=γ.μ z*dd d z):=by
  let K:=filledJuliaSet d a
  let f:=criticalIter d a
  let G:=conjugateIter d a D
  have hDyn: G∘D=D∘f:=funext fun z=>by simp [G,conjugateIter,f]
  have hGood:=GeneralMultibrot.RigidityMRMT.qc_good_differential hD
  have hInv:∀ᵐ z:ℂ,z∈K → β.μ (f z)*conj (dd d z)=β.μ z*dd d z:=by
    filter_upwards [hGood,ae_criticalIter d (by omega:0<d) a hGood] with z hz hz' hKz
    have hG:DifferentiableAt ℂ G (D z):=hHol.differentiableAt (hW.mem_nhds (hKW (mem_image_of_mem D hKz)))
    obtain ⟨e₁,e₂⟩:=wirtinger_comp (F:=G) (G:=⇑D) (hG.restrictScalars ℝ) hz.1
    simp only [dz_eq_deriv_of_differentiableAt_complex hG,dzbar_eq_zero_of_differentiableAt_complex hG,
      zero_mul,add_zero] at e₁ e₂
    change dz (G∘D) z=_ at e₁
    change dzbar (G∘D) z=_ at e₂
    rw [hDyn] at e₁ e₂
    obtain ⟨e₃,e₄⟩:=wirtinger_precompose_criticalIter d a z hz'.1
    change dz (D∘f) z=dz (⇑D) (f z)*dd d z at e₃
    change dzbar (D∘f) z=dzbar (⇑D) (f z)*conj (dd d z) at e₄
    have hB1:dzbar (⇑D) (f z)=β.μ (f z)*dz (⇑D) (f z):=hz'.2.2.2.2
    have hB2:dzbar (⇑D) z=β.μ z*dz (⇑D) z:=hz.2.2.2.2
    rw [hB1] at e₄
    rw [hB2] at e₂
    have hh₁:deriv G (D z)*dz (⇑D) z=dz (⇑D) (f z)*dd d z:=e₁.symm.trans e₃
    have hh₂:deriv G (D z)*(β.μ z*dz (⇑D) z)=
      β.μ (f z)*dz (⇑D) (f z)*conj (dd d z):=e₂.symm.trans e₄
    apply mul_left_cancel₀ hz'.2.2.1
    linear_combination β.μ z*hh₁-hh₂
  let μ:ℂ → ℂ:=K.indicator β.μ
  have hm:Measurable μ:=β.measurable.indicator (isClosed_filledJuliaSet hd a).measurableSet
  have hB:∀ᵐ z:ℂ,‖μ z‖≤β.normInf:=by
    filter_upwards [GeneralMultibrot.RigidityMRMT.ae_norm_le_normInf β] with z hz
    by_cases h:z∈K
    · rw [show μ z=β.μ z from indicator_of_mem h _];exact hz
    · rw [show μ z=0 from indicator_of_notMem h _,norm_zero];exact β.normInf_nonneg
  obtain ⟨γ,hγ⟩:=GeneralMultibrot.RigidityMRMT.exists_beltramiCoeff hm β.normInf_lt_one hB
  have hγoff:∀z∉K,γ.μ z=0:=fun z hz=>by rw [hγ];exact indicator_of_notMem hz _
  have hKf(z:ℂ):f z∈K↔z∈K:=by change z∈(criticalIter d a)⁻¹'filledJuliaSet d a↔_;rw [preimage_filledJuliaSet hd a]
  have hγinv:∀ᵐ z:ℂ,γ.μ (f z)*conj (dd d z)=γ.μ z*dd d z:=by
    filter_upwards [hInv] with z hz
    by_cases he:z∈K
    · rw [hγ,show μ (f z)=β.μ (f z) from indicator_of_mem ((hKf z).2 he) _,
        show μ z=β.μ z from indicator_of_mem he _]
      exact hz he
    · rw [hγ,show μ (f z)=0 from indicator_of_notMem (fun h=>he ((hKf z).1 h)) _,
        show μ z=0 from indicator_of_notMem he _,zero_mul,zero_mul]
  exact ⟨γ,fun z hz=>by rw [hγ];exact indicator_of_mem hz _,hγoff,hγinv⟩

/-- Actual boundary model rigidity makes the limiting exterior
mating affine on the genuine original exterior, without any
assumption of absence of invariant line fields in the limit
model (which may have Fatou interiors). -/
theorem actual_boundary_mating_limit_affine_exterior {d:ℕ}(hd:2≤d){a:ℂ}
    (ha:a∈frontier (multibrotSet d))
    {H D:ℂ≃ₜℂ}{α β:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H α)(hD:NoWanderingDomains.IsQCAnalytic D β)
    {K:Set ℂ}(hImg:H '' K=filledJuliaSet d a)
    (hHhyb:∀ᵐ z:ℂ,z∈K → DifferentiableAt ℂ H z)
    {W:Set ℂ}(hW:IsOpen W)(hKW:D '' filledJuliaSet d a⊆W)
    (hG:DifferentiableOn ℂ (conjugateIter d a D) W)
    (hKo:IsOpen Kᶜ)(hA:DifferentiableOn ℂ (D∘H) Kᶜ):
    ∃u v:ℂ,u≠0∧∀z∉K,D (H z)=u*z+v:=by
  obtain ⟨γ,hγ,hOff,hInv⟩:=actual_local_conjugacy_supported_coefficient hd hD hW hKW hG
  obtain ⟨E,hE,hEid,hE0,hEImg,_⟩:=actual_boundary_invariant_coefficient_exterior_identity hd ha γ hOff hInv
  let P:ℂ → ℂ:=D∘E.symm
  have hEH:hE.1.1.homeomorph (⇑E)=E:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γI,hI⟩:=hE.inverse_isQCAnalytic
  rw [hEH] at hI
  obtain ⟨γP,hP⟩:=qc_comp hD hI
  have hAE:∀ᵐ z:ℂ,z∈filledJuliaSet d a → DifferentiableAt ℂ P (E z):=by
    filter_upwards [GeneralMultibrot.RigidityMRMT.qc_good_differential hE,
      GeneralMultibrot.RigidityMRMT.qc_good_differential hD] with z hz hz' hKz
    have hEq:dzbar (⇑D) z=γ.μ z*dz (⇑D) z:=by
      rw [hγ z hKz]
      exact hz'.2.2.2.2
    exact holomorphic_quotient_at hz'.1 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hEq hz.2.2.2.2
  have hPae:∀ᵐ w:ℂ,w∈filledJuliaSet d a → DifferentiableAt ℂ P w:=by
    filter_upwards [ae_inverse_of_null_image E (GeneralMultibrot.RigidityMRMT.qc_image_null hE) hAE] with w hw hwK
    obtain ⟨z,hz,hEq⟩:=hEImg.symm ▸ hwK
    subst w
    simpa only [E.symm_apply_apply] using hw (by simpa only [E.symm_apply_apply] using hz)
  have hOut:EqOn (P∘H) (D∘H) Kᶜ:=by
    intro z hz
    have hHZ:H z∉filledJuliaSet d a:=by
      intro he
      obtain ⟨u,hu,he'⟩:=hImg.symm ▸ he
      exact hz (H.injective he' ▸ hu)
    have hE':E.symm (H z)=H z:=E.injective (by rw [E.apply_symm_apply,hEid _ (subset_closure hHZ)])
    change D (E.symm (H z))=D (H z)
    rw [hE']
  have hHole:DifferentiableOn ℂ (P∘H) Kᶜ:=hA.congr hOut
  have hBoth:∀ᵐ z:ℂ,DifferentiableAt ℂ (P∘H) z:=by
    filter_upwards [hHhyb,GeneralMultibrot.ActualAKLSQCLocalDistortion.actual_qc_ae_pull hH hPae] with z hz hz'
    by_cases he:z∈K
    · exact (hz' (hImg ▸ mem_image_of_mem H he)).comp z (hz he)
    · exact hHole.differentiableAt (hKo.mem_nhds he)
  obtain ⟨δ,hPH⟩:=qc_comp hP hH
  have hWeak:WeakActualGradientOn (P∘H) univ:=fun φ hφ hc hs v=>qc_weakActualGradient hPH φ hφ hc hs v
  have hHol:Differentiable ℂ (P∘H):=differentiableOn_univ.1
    (holomorphicOn_of_weakGradient_ae_complex isOpen_univ hPH.1.1.continuous.continuousOn hWeak
      (hBoth.mono fun z hz _=>hz))
  obtain ⟨u,v,hu,hEq⟩:=NoWanderingDomains.eq_affine_of_differentiable_of_injective hHol ((D.injective.comp E.symm.injective).comp H.injective)
  exact ⟨u,v,hu,fun z hz=>(hOut hz).symm.trans (congrFun hEq z)⟩

end GeneralMultibrot.ActualPrimitiveMatingBoundaryAffine
