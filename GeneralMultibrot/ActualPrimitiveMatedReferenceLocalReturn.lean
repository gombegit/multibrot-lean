/- Local invariant straightening of the ACTUAL mated reference
Q=R f_a R⁻¹. The reference R is a fixed QC map, not assumed
holomorphic on the filled set or replaced by the bare polynomial.
Holomorphic input Q on the chosen return domain plus exact tower
invariance is sufficient. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedReferenceLocalReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ComplexConjugate
open NoWanderingDomains hiding dz dzbar
open GeneralMultibrot
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityWeyl
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
namespace GeneralMultibrot.ActualPrimitiveMatedReferenceLocalReturn
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_mated_reference_ae_pullback {d:ℕ}(hd:2≤d){a:ℂ}
    {R:ℂ≃ₜℂ}{γ:BeltramiCoeff}(hR:IsQCAnalytic R γ)
    {P:ℂ→Prop}(hP:∀ᵐ z:ℂ,P z):
    ∀ᵐ z:ℂ,P (conjugateIter d a R z):=by
  have hRh:hR.1.1.homeomorph (⇑R)=R:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γI,hRI⟩:=hR.inverse_isQCAnalytic
  rw[hRh] at hRI
  have h1:=ae_inverse_of_null_image R.symm
    (GeneralMultibrot.RigidityMRMT.qc_image_null hRI) hP
  have h2:=ae_criticalIter d (by omega:0<d) a h1
  have h3:=ae_inverse_of_null_image R (GeneralMultibrot.RigidityMRMT.qc_image_null hR) h2
  exact h3.mono (fun z hz=>by simpa[conjugateIter] using hz)

/-- Reference Q is a literal global QC conjugate. Off its one
critical point there are genuine global QC maps agreeing with Q
as germs, even though Q is not globally holomorphic. -/
theorem actual_mated_reference_qc_germ {d:ℕ}(hd:2≤d){a:ℂ}
    {R:ℂ≃ₜℂ}{γ:BeltramiCoeff}(hR:IsQCAnalytic R γ){z:ℂ}(hz:z≠R 0):
    ∃F:ℂ→ℂ,∃b:BeltramiCoeff,IsQCAnalytic F b∧F=ᶠ[𝓝 z] conjugateIter d a R:=by
  have hRh:hR.1.1.homeomorph (⇑R)=R:=Homeomorph.ext fun w=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γI,hRI⟩:=hR.inverse_isQCAnalytic
  rw[hRh] at hRI
  have hp:R.symm z≠0:=fun he=>hz (by rw[←he];exact (R.apply_symm_apply z).symm)
  have hDer:deriv (criticalIter d a) (R.symm z)≠0:=by
    rw[(hasDerivAt_criticalIter d a (R.symm z)).deriv]
    exact mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hp)
  obtain ⟨F,b,hF,hEq⟩:=qc_extend_holomorphic_germ
    (f:=criticalIter d a) (by unfold criticalIter;fun_prop) hDer
  obtain ⟨bI,hFI⟩:=qc_comp hF hRI
  obtain ⟨bG,hG⟩:=qc_comp hR hFI
  refine ⟨R∘F∘R.symm,bG,hG,?_⟩
  filter_upwards[hEq.comp_tendsto (R.symm.continuous.continuousAt.tendsto (x:=z))] with w hw
  exact congrArg R hw

/-- Actual mated reference local invariant straightening: only
holomorphicity on the chosen reference trap is used, and the a.e.
regularity/weak gradients come from its exact QC polynomial model. -/
theorem actual_mated_local_invariant_conjugate
    {d:ℕ}(hd:2≤d){a:ℂ}{R D:ℂ≃ₜℂ}{γ β:BeltramiCoeff}
    (hR:IsQCAnalytic R γ)(hD:IsQCAnalytic D β)
    {A:Set ℂ}(hA:IsOpen A)
    (hQ:DifferentiableOn ℂ (conjugateIter d a R) A)
    {seed:ℂ→ℂ}
    (hT:Tower (conjugateIter d a R) A (refRotation (conjugateIter d a R)) seed β.μ):
    DifferentiableOn ℂ (D∘conjugateIter d a R∘D.symm) (D '' A):=by
  let Q:=conjugateIter d a R
  let G:=D∘Q∘D.symm
  have hInv:∀z∈A,β.μ (Q z)*conj (deriv Q z)=β.μ z*deriv Q z:=by
    intro z hz
    have he:=hT.inn z hz
    change β.μ z=refRotation Q z*β.μ (Q z) at he
    by_cases hzero:deriv Q z=0
    · simp[hzero]
    · rw[he,refRotation];field_simp[hzero] <;> ring
  have hGood:=GeneralMultibrot.RigidityMRMT.qc_good_differential hD
  have hAEd:∀ᵐ z:ℂ,z∈A→DifferentiableAt ℂ G (D z):=by
    filter_upwards[hGood,actual_mated_reference_ae_pullback hd hR hGood] with z hz hz' hza
    have hQz : DifferentiableAt ℂ Q z := hQ.differentiableAt (hA.mem_nhds hza)
    have hμ:dzbar (fun u=>D (Q u)) z=β.μ z*dz (fun u=>D (Q u)) z:=by
      obtain ⟨hZ,hBar⟩:=wirtinger_comp (F:=⇑D) (G:=Q) hz'.1 (hQz.restrictScalars ℝ)
      simp only[dz_eq_deriv_of_differentiableAt_complex hQz,
        dzbar_eq_zero_of_differentiableAt_complex hQz,map_zero,mul_zero,add_zero,zero_mul] at hZ hBar
      have hEq:dzbar (⇑D) (Q z)=β.μ (Q z)*dz (⇑D) (Q z):=hz'.2.2.2.2
      rw[hZ,hBar,hEq]
      linear_combination dz D (Q z)*hInv z hza
    exact holomorphic_quotient_at (hz'.1.comp z (hQz.restrictScalars ℝ))
      hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hμ hz.2.2.2.2
  have hAE:∀ᵐ w:ℂ,w∈D '' A→DifferentiableAt ℂ G w:=by
    filter_upwards[ae_inverse_of_null_image D (GeneralMultibrot.RigidityMRMT.qc_image_null hD) hAEd]
      with w hw hwA
    obtain ⟨z,hz,rfl⟩:=hwA
    simpa only[D.symm_apply_apply] using hw (by simpa only[D.symm_apply_apply] using hz)
  have hDhome:hD.1.1.homeomorph (⇑D)=D:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨βI,hI⟩:=hD.inverse_isQCAnalytic
  rw[hDhome] at hI
  have hGo:IsOpen (D '' A):=D.isOpenMap _ hA
  have hReg:∀w∈D '' A,w≠D (R 0)→DifferentiableAt ℂ G w:=by
    intro w hw hw0
    let z:=D.symm w
    have hz:z≠R 0:=by intro e;exact hw0 (by rw[←e];exact (D.apply_symm_apply w).symm)
    obtain ⟨F,γ',hF,hLocal⟩:=actual_mated_reference_qc_germ hd hR hz
    obtain ⟨γ₁,hFI⟩:=qc_comp hF hI
    obtain ⟨γ₂,hW⟩:=qc_comp hD hFI
    let W:=D∘F∘D.symm
    have hEq:W=ᶠ[𝓝 w]G:=by
      filter_upwards[hLocal.comp_tendsto (D.symm.continuous.continuousAt.tendsto (x:=w))] with u hu
      exact congrArg D hu
    obtain ⟨O,hEqO,hOo,hwO⟩:=_root_.mem_nhds_iff.mp hEq
    let V:=O∩D '' A
    have hVo:IsOpen V:=hOo.inter hGo
    have hwV:w∈V:=⟨hwO,hw⟩
    have hWAe:∀ᵐ u:ℂ,u∈V→DifferentiableAt ℂ W u:=by
      filter_upwards[hAE] with u hu huv
      have hLocal':W=ᶠ[𝓝 u]G:=Filter.eventually_of_mem (hOo.mem_nhds huv.1) hEqO
      exact (hu huv.2).congr_of_eventuallyEq hLocal'
    have hWeak:WeakActualGradientOn W V:=fun φ hφ hcs hs v=>qc_weakActualGradient hW φ hφ hcs (subset_univ _) v
    have hHolo:=holomorphicOn_of_weakGradient_ae_complex hVo hW.1.1.continuous.continuousOn hWeak hWAe
    exact (hHolo.differentiableAt (hVo.mem_nhds hwV)).congr_of_eventuallyEq hEq.symm
  intro w hw
  by_cases hn:w=D (R 0)
  · subst w
    have hGc:Continuous G:=D.continuous.comp ((continuous_conjugateIter d a R).comp D.symm.continuous)
    have hAt:AnalyticAt ℂ G (D (R 0)):=analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (by filter_upwards[self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hGo.mem_nhds hw)] with z hz hzo
          exact hReg z hzo hz) hGc.continuousAt
    exact hAt.differentiableAt.differentiableWithinAt
  · exact (hReg w hw hn).differentiableWithinAt

end GeneralMultibrot.ActualPrimitiveMatedReferenceLocalReturn
