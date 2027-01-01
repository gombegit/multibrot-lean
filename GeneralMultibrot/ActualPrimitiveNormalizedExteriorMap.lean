/- External comparison of the literal normalized marked output.
The affine critical-anchor normalization is inverted explicitly;
the same physical interpolation/principal quotient is used.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedLabelFullExterior
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
namespace GeneralMultibrot.ActualPrimitiveNormalizedExteriorMap
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem actual_normalized_exterior_map
    {H D Φ J:ℂ≃ₜℂ}{u:ℂ}(hu:u≠0)
    (hJ:∀z,J z=u*(D (H z)-D (H 0)))
    {V:Set ℂ}(hHol:DifferentiableOn ℂ (Φ∘D.symm) (D '' (H '' V))):
    let L:=((J.symm.trans H).trans Φ)
    (∀z,L (J z)=Φ (H z))∧DifferentiableOn ℂ L (J '' V):=by
  dsimp only
  let A:ℂ≃ₜℂ:=(Homeomorph.addRight (-D (H 0))).trans (Homeomorph.mulLeft₀ u hu)
  have hA(z:ℂ):A z=u*(z-D (H 0)):=by simp[A,sub_eq_add_neg]
  have hAI(z:ℂ):A.symm z=D (H 0)+u⁻¹*z:=by
    apply A.injective
    rw[A.apply_symm_apply,hA]
    have he:D (H 0)+u⁻¹*z-D (H 0)=u⁻¹*z:=by ring
    rw[he,←mul_assoc,mul_inv_cancel₀ hu,one_mul]
  have hAJ:J=(H.trans D).trans A:=Homeomorph.ext fun z=>by change J z=A (D (H z));rw[hJ,hA]
  have hForm:(⇑((J.symm.trans H).trans Φ):ℂ→ℂ)=Φ∘D.symm∘A.symm:=by
    ext z
    rw[hAJ]
    change Φ (H (H.symm (D.symm (A.symm z))))=Φ (D.symm (A.symm z))
    rw[H.apply_symm_apply]
  have hAd:Differentiable ℂ A.symm:=by
    rw[show (⇑A.symm:ℂ→ℂ)=fun z=>D (H 0)+u⁻¹*z from funext hAI]
    fun_prop
  refine ⟨fun z=>by simp,?_⟩
  rw[hForm]
  apply hHol.comp hAd.differentiableOn
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨H z,mem_image_of_mem H hz,?_⟩
  rw[hAJ]
  exact (A.symm_apply_apply (D (H z))).symm
end GeneralMultibrot.ActualPrimitiveNormalizedExteriorMap
