/- When the inserted model is precisely the input's own hybrid
model, the actual exterior mating is a global affine change
of the SAME physical return. The literal cross(a,a) is identity
outside K(a); inside, both hybrid maps are AE conformal and the
actual QC null-preimage law gives the chain rule. Normalized jet
and mark remove the finite root-of-unity phase. -/
module
public import GeneralMultibrot.ActualPrimitiveNormalizedMating
public import GeneralMultibrot.ActualPrimitiveAffineNormalizedRotation
public import GeneralMultibrot.EntireInjectiveAffine

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityWeyl
open GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.ActualPrimitiveAffineNormalizedRotation
namespace GeneralMultibrot.ActualPrimitiveCanonicalSameMatingBase
set_option maxHeartbeats 2500000

theorem actual_cross_same_exterior {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d):
    EqOn (cross d hd a a) id (filledJuliaSet d a)ᶜ:=by
  intro z hz
  have hDom:(a,z)∈dynamicalDomain d:=by
    change greenPotential d a 0<greenPotential d a z
    rw[greenPotential_zero_of_mem hd ha]
    exact greenPotential_pos_of_not_mem_filled hd hz
  exact (globalChart d hd).chi_phi _ hDom

theorem actual_same_model_mating_affine {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)
    {H R:ℂ≃ₜℂ}{βH βR:BeltramiCoeff}
    (hH:IsQCAnalytic H βH)(hR:IsQCAnalytic R βR)
    {K:Set ℂ}(hK:IsClosed K)(hIm:H '' K=filledJuliaSet d a)
    (hHybridH:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ H z)
    (hHybridR:∀ᵐ w:ℂ,w∈filledJuliaSet d a→DifferentiableAt ℂ R w)
    (hExterior:DifferentiableOn ℂ (R∘cross d hd a a∘H) (H⁻¹'(filledJuliaSet d a)ᶜ)):
    ∃«λ» c:ℂ,«λ»≠0∧∀z,R (H z)=«λ»*z+c:=by
  have hHC:H⁻¹'(filledJuliaSet d a)=K:=by
    rw[←hIm]
    ext z;constructor
    · rintro ⟨w,hw,he⟩;exact H.injective he ▸ hw
    · exact fun hz=>⟨z,hz,rfl⟩
  have hK':H⁻¹'(filledJuliaSet d a)ᶜ=Kᶜ:=by rw[preimage_compl,hHC]
  have hExt:DifferentiableOn ℂ (R∘H) Kᶜ:=by
    have he:=hExterior
    rw[hK'] at he
    apply he.congr
    intro z hz
    have hz':H z∈(filledJuliaSet d a)ᶜ:=by
      rw[←hIm];rintro ⟨w,hw,he⟩;exact hz (H.injective he ▸ hw)
    simp only[Function.comp_apply,actual_cross_same_exterior hd ha hz',id_eq]
  have hE:hH.1.1.homeomorph (⇑H)=H:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨βI,hI⟩:=hH.inverse_isQCAnalytic
  rw[hE] at hI
  have hAE:∀ᵐ z:ℂ,DifferentiableAt ℂ (R∘H) z:=by
    filter_upwards[hHybridH,ae_inverse_of_null_image H.symm (qc_image_null hI) hHybridR] with z hzH hzR
    by_cases hz:z∈K
    · have hHz:H z∈filledJuliaSet d a:=hIm ▸ mem_image_of_mem H hz
      have hr:DifferentiableAt ℂ R (H z):=by simpa using hzR (by simpa using hHz)
      exact hr.comp z (hzH hz)
    · exact hExt.differentiableAt (hK.isOpen_compl.mem_nhds hz)
  obtain ⟨β,hComp⟩:=qc_comp hR hH
  have hHol:Differentiable ℂ (R∘H):=by
    intro z
    exact (holomorphicOn_of_weakGradient_ae_complex isOpen_univ
      (R.continuous.comp H.continuous).continuousOn (qc_weakActualGradient hComp)
      (hAE.mono fun _ h _=>h)).differentiableAt (by simp)
  have hAff:=GeneralMultibrot.EntireInjectiveAffine.entire_injective_affine hHol (R.injective.comp H.injective)
  have hLambdaArg:deriv (R∘H) 0≠0:=by
    intro he
    apply (one_ne_zero : (1 : ℂ) ≠ 0)
    apply R.injective.comp H.injective
    simpa only [he,zero_mul,zero_add] using hAff 1
  exact ⟨deriv (R∘H) 0,(R∘H) 0,hLambdaArg,hAff⟩

/-- Canonical same-class mating has only the finite root-of-unity
normalization ambiguity; actual common phase mark removes it.
The conjugacy is on the literal common analytic neighborhood. -/
theorem actual_same_mating_base_normalized_identity
    {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)
    {H R:ℂ≃ₜℂ}{βH βR:BeltramiCoeff}
    (hH:IsQCAnalytic H βH)(hR:IsQCAnalytic R βR)
    {K:Set ℂ}(hK:IsClosed K)(hIm:H '' K=filledJuliaSet d a)
    (hHybridH:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ H z)
    (hHybridR:∀ᵐ w:ℂ,w∈filledJuliaSet d a→DifferentiableAt ℂ R w)
    (hExterior:DifferentiableOn ℂ (R∘cross d hd a a∘H) (H⁻¹'(filledJuliaSet d a)ᶜ))
    (h0:R (H 0)=0){m:ℂ}(hm:m≠0)(hMark:R (H m)=m)
    {f g:ℂ→ℂ}{O:Set ℂ}
    (hConj:∀z∈O,H (f z)=criticalIter d a (H z))
    (hModel:∀w:ℂ,g (R w)=R (criticalIter d a w)):
    (∀z,R (H z)=z)∧EqOn f g O:=by
  obtain ⟨«λ»,c,hLambdaArg,hAff⟩:=actual_same_model_mating_affine hd ha hH hR hK hIm hHybridH hHybridR hExterior
  have hc:c=0:=by have he:=hAff 0;simpa [h0] using he.symm
  have hLambdaArgm:«λ»*m=m:=by have he:=hAff m;simpa [hc,hMark] using he.symm
  have hLam:«λ»=1:=mul_right_cancel₀ hm (by simpa using hLambdaArgm)
  have hId(z:ℂ):R (H z)=z:=by rw[hAff,hLam,hc,one_mul,add_zero]
  refine ⟨hId,?_⟩
  intro z hz
  calc
    f z=R (H (f z)):=(hId _).symm
    _=R (criticalIter d a (H z)):=congrArg R (hConj z hz)
    _=g (R (H z)):=(hModel (H z)).symm
    _=g z:=congrArg g (hId z)

end GeneralMultibrot.ActualPrimitiveCanonicalSameMatingBase
