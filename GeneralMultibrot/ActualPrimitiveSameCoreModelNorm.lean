/- Same exact connected physical core and genuine hybrid maps imply
equal modulus of the two normalized model parameters. This is the
only label normalization needed by the moving uniform cap lemma;
it is not a global straightening continuity assumption. -/
module
public import GeneralMultibrot.ActualPrimitiveConnectedHybridUniqueness
public import GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualPrimitiveConnectedHybridUniqueness
open GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
open GeneralMultibrot.PolynomialCovering (criticalIter_zero)
namespace GeneralMultibrot.ActualPrimitiveSameCoreModelNorm
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_same_connected_hybrid_core_model_norm {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)(ha0:a≠0)
    {K U V:Set ℂ}(hU:IsOpen U)(hV:IsOpen V)(hKU:K⊆U)(hKV:K⊆V)
    {F:ℂ→ℂ}{H G:ℂ≃ₜℂ}{βH βG:BeltramiCoeff}
    (hH:IsQCAnalytic H βH)(hG:IsQCAnalytic G βG)(hH0:H 0=0)(hG0:G 0=0)
    (hHM:H ''K=filledJuliaSet d a)(hGM:G ''K=filledJuliaSet d b)
    (hHC:∀z∈U,H (F z)=criticalIter d a (H z))
    (hGC:∀z∈V,G (F z)=criticalIter d b (G z))
    (hHAE:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ H z)
    (hGAE:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ G z):
    ‖b‖=‖a‖:=by
  let S:=H.symm.trans G
  have hHE:hH.1.1.homeomorph (⇑H)=H:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨βI,hI⟩:=hH.inverse_isQCAnalytic
  rw[hHE] at hI
  obtain ⟨γ,hSQC⟩:=qc_comp hG hI
  have hSQC':IsQCAnalytic S γ:=hSQC
  have hS0:S 0=0:=by change G (H.symm 0)=0;rw[←hH0,H.symm_apply_apply,hG0,hH0]
  have haK:a∈filledJuliaSet d a:=by
    rw[mem_filledJuliaSet_iff_green hd]
    nth_rw 2 [←criticalIter_zero (by omega:d>0) a]
    rw[greenPotential_step d hd,
      greenPotential_zero_of_mem hd ha,mul_zero]
  let O:=H ''(U∩V)
  have hO:IsOpen O:=H.isOpenMap _ (hU.inter hV)
  have hKO:filledJuliaSet d a⊆O:=hHM ▸ image_mono (subset_inter hKU hKV)
  have hSC:∀z∈O,criticalIter d b (S z)=S (criticalIter d a z):=by
    rintro _ ⟨z,hz,rfl⟩
    change criticalIter d b (G (H.symm (H z)))=G (H.symm (criticalIter d a (H z)))
    rw[H.symm_apply_apply,←hHC z hz.1,H.symm_apply_apply,hGC z hz.2]
  have hSAE:∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ S z:=by
    rw[←hHM]
    exact actual_globalized_hybrid_comparison_ae hH hG hHAE hGAE
  obtain ⟨«λ»,hLambdaArg,hLambdaArgP,hba,hEq⟩:=actual_connected_hybrid_affine_on_fill hd ha hb
    hSQC' hS0 haK ha0 hO hKO hSC hSAE
  rw[hba,norm_mul,Complex.norm_eq_one_of_pow_eq_one hLambdaArgP (by omega),one_mul]
end GeneralMultibrot.ActualPrimitiveSameCoreModelNorm
