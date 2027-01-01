/- Normalize the actual exterior mating at 0 and 1 without enlarging
its QC bound. The normalized return remains holomorphic on a true
fixed low-model Green neighborhood, and the newly inserted model's
filled set retains AE conformality. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open GeneralMultibrot GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveExteriorMating GeneralMultibrot.ActualPrimitiveMatingReturn
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualPrimitiveNormalizedMating
set_option maxHeartbeats 2200000

theorem actual_normalized_mating {d:ℕ}(hd:2≤d){a a':ℂ}
    (ha:a∈multibrotSet d)(ha':a'∈multibrotSet d)
    {H:ℂ≃ₜℂ}{β:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H β)
    {O:Set ℂ}(hO:IsOpen O){g:ℂ → ℂ}(hg:DifferentiableOn ℂ g O)
    (hConj:∀z∈O,H (g z)=criticalIter d a (H z))
    {ξ:ℝ}(hξ:0<ξ)(hCollar:{w|greenPotential d a w<ξ}⊆H '' O):
    ∃D:ℂ≃ₜℂ,∃γ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic D γ∧γ.K≤β.K∧D 0=0∧D 1=1∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d a'  →  DifferentiableAt ℂ D z)∧
      DifferentiableOn ℂ (D ∘ cross d hd a a' ∘ H) (H⁻¹'(filledJuliaSet d a)ᶜ)∧
      DifferentiableOn ℂ (conjugateIter d a' D) (D '' {z|greenPotential d a' z<ξ}):=by
  obtain ⟨D,γ,hD,hK,hZero,hI,hG⟩:=actual_mate_holomorphic_return hd ha ha' hH hO hg hConj hξ hCollar
  let u:=D 1-D 0
  have hu:u≠0:=sub_ne_zero.mpr fun h=>one_ne_zero (D.injective h)
  let L:ℂ≃ₜℂ:=(Homeomorph.subRight (D 0)).trans (Homeomorph.mulLeft₀ u⁻¹ (inv_ne_zero hu))
  have hL(z:ℂ):L z=u⁻¹*(z-D 0):=rfl
  have hLI(z:ℂ):L.symm z=u*z+D 0:=by
    apply L.injective
    rw [L.apply_symm_apply,hL,add_sub_cancel_right,inv_mul_cancel_left₀ hu]
  have hLd:Differentiable ℂ L:=by
    have he:(⇑L:ℂ → ℂ)=fun z=>u⁻¹*(z-D 0):=funext hL
    rw [he];fun_prop
  have hLId:Differentiable ℂ L.symm:=by
    have he:(⇑L.symm:ℂ → ℂ)=fun z=>u*z+D 0:=funext hLI
    rw [he];fun_prop
  obtain ⟨η,hη,hηK⟩:=actual_affine_K_one (inv_ne_zero hu) (-(u⁻¹*D 0))
  have hLQC:NoWanderingDomains.IsQCAnalytic L η:=by
    convert hη using 1
    funext z;rw [hL];ring
  let E:=D.trans L
  obtain ⟨δ,hδ,hδK⟩:=actual_qc_comp_bound hLQC hD
  have hK':δ.K≤β.K:=by rw [hηK,one_mul] at hδK;exact hδK.trans hK
  have hEQC:NoWanderingDomains.IsQCAnalytic E δ:=hδ
  have hE0:E 0=0:=by change L (D 0)=0;rw [hL,sub_self,mul_zero]
  have hE1:E 1=1:=by change L (D 1)=1;rw [hL,show D 1-D 0=u from rfl,inv_mul_cancel₀ hu]
  have hEhyb:∀ᵐ z:ℂ,z∈filledJuliaSet d a'  →  DifferentiableAt ℂ E z:=by
    filter_upwards [GeneralMultibrot.RigidityMRMT.qc_good_differential hD] with z hz hzK
    have hEq:dzbar (⇑D) z=γ.μ z*dz (⇑D) z:=hz.2.2.2.2
    have hDhol:DifferentiableAt ℂ D z:=differentiableAt_complex_of_dzbar_zero hz.1
      (by rw [hEq,hZero z hzK,zero_mul])
    exact (hLd (D z)).comp z hDhol
  have hEext:DifferentiableOn ℂ (E ∘ cross d hd a a' ∘ H) (H⁻¹'(filledJuliaSet d a)ᶜ):=
    hLd.differentiableOn.comp hI (mapsTo_univ _ _)
  let Ω:={z:ℂ|greenPotential d a' z<ξ}
  have hEimg:E '' Ω=L '' (D '' Ω):=by rw [image_image];rfl
  have hGform:conjugateIter d a' E=L ∘ conjugateIter d a' D ∘ L.symm:=by
    funext z;rfl
  have hGnew:DifferentiableOn ℂ (conjugateIter d a' E) (E '' Ω):=by
    rw [hEimg,hGform]
    exact hLd.differentiableOn.comp (hG.comp hLId.differentiableOn (by
      rintro w ⟨z,hz,rfl⟩;simpa only [L.symm_apply_apply] using hz)) (mapsTo_univ _ _)
  exact ⟨E,δ,hEQC,hK',hE0,hE1,hEhyb,hEext,hGnew⟩

end GeneralMultibrot.ActualPrimitiveNormalizedMating
