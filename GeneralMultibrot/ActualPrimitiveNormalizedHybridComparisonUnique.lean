/- Independent choice of the two local hybrid charts is now harmless:
compare their true QC globalizations, propagate the local conjugacy
through a common physical neighborhood of the same fill, use the
a.e. complex chain rule on that fill, and apply connected hybrid
uniqueness plus the normalized external access. -/
module
public import GeneralMultibrot.ActualPrimitiveConnectedHybridUniqueness
public import GeneralMultibrot.ActualPrimitiveNormalizedGlobalExternalMark
public import GeneralMultibrot.ActualPrimitiveNormalizedModelRotationUnique
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.ActualPrimitiveConnectedHybridUniqueness
open GeneralMultibrot.ActualPrimitiveNormalizedModelRotationUnique
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
set_option maxHeartbeats 4500000

/-- The two globalized hybrid charts have complex-differentiable
comparison a.e. on their same transported fill. No assumption of
zero area or nonempty interior is made. -/
theorem actual_globalized_hybrid_comparison_ae
    {K:Set ℂ}{G1 G2:ℂ≃ₜℂ}{β1 β2:BeltramiCoeff}
    (hG1:IsQCAnalytic G1 β1)(hG2:IsQCAnalytic G2 β2)
    (h1:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ G1 z)
    (h2:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ G2 z):
    ∀ᵐ w:ℂ,w∈G1 ''K→DifferentiableAt ℂ (G2∘G1.symm) w:=by
  have hPre:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ (G2∘G1.symm) (G1 z):=by
    filter_upwards[h1,h2,qc_good_differential hG1] with z h1z h2z hGood hzK
    have h1D:=h1z hzK
    have h2D:=h2z hzK
    have hne:deriv G1 z≠0:=by
      rw[←dz_eq_deriv_of_differentiableAt_complex h1D]
      exact hGood.2.2.1
    have hD:HasDerivAt (G1:ℂ→ℂ) (deriv G1 z) (G1.symm (G1 z)):=by
      rw[G1.symm_apply_apply];exact h1D.hasDerivAt
    have he:(G1∘G1.symm)=ᶠ[𝓝 (G1 z)]id:=
      Eventually.of_forall fun w=>G1.apply_symm_apply w
    have hInv:=HasDerivAt.of_comp_left G1.symm.continuous.continuousAt hD
      (hasDerivAt_id (G1 z)) hne he
    have h2D':DifferentiableAt ℂ G2 (G1.symm (G1 z)):=by
      rw[G1.symm_apply_apply]
      exact h2D
    exact h2D'.comp (G1 z) hInv.differentiableAt
  filter_upwards[ae_inverse_of_null_image G1 (qc_image_null hG1) hPre] with w hw hwK
  obtain ⟨z,hz,rfl⟩:=hwK
  simpa only [G1.symm_apply_apply] using hw (by rw [G1.symm_apply_apply];exact hz)

/-- Entire locally hybrid conjugate normalized marked unicritical
models have identical parameters and identical physical coordinates
on the same filled set. All external marking is attached to one
literal nonzero point of the common original physical fill. -/
theorem actual_two_globalized_normalized_hybrid_models_equal {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {K:Set ℂ}{F:ℂ→ℂ}{m:ℂ}(h0:(0:ℂ)∈K)(hm:m∈K)(hm0:m≠0)
    {G1 G2:ℂ≃ₜℂ}{β1 β2:BeltramiCoeff}
    (hG1:IsQCAnalytic G1 β1)(hG2:IsQCAnalytic G2 β2)
    (hG10:G1 0=0)(hG20:G2 0=0)
    (hImg1:G1 ''K=filledJuliaSet d a)(hImg2:G2 ''K=filledJuliaSet d b)
    {O:Set ℂ}(hO:IsOpen O)(hKO:K⊆O)
    (hConj1:∀z∈O,G1 (F z)=criticalIter d a (G1 z))
    (hConj2:∀z∈O,G2 (F z)=criticalIter d b (G2 z))
    (hHy1:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ G1 z)
    (hHy2:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ G2 z)
    (hMark1:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a 1) (𝓝[>]0) (𝓝 (G1 m)))
    (hMark2:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b 1) (𝓝[>]0) (𝓝 (G2 m))):
    a=b∧EqOn G1 G2 K:=by
  let H:ℂ≃ₜℂ:=G1.symm.trans G2
  have hH1:hG1.1.1.homeomorph (⇑G1)=G1:=
    Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨βI,hI⟩:=hG1.inverse_isQCAnalytic
  rw[hH1] at hI
  obtain ⟨βH,hH⟩:=qc_comp hG2 hI
  have hH':IsQCAnalytic H βH:=hH
  have hH0:H 0=0:=by
    change G2 (G1.symm 0)=0
    rw[show G1.symm 0 = 0 by exact G1.symm_apply_eq.mpr hG10.symm,hG20]
  let O1:=G1 ''O
  have hO1:IsOpen O1:=G1.isOpenMap _ hO
  have hK1O1:filledJuliaSet d a⊆O1:=hImg1 ▸ image_mono hKO
  have hLocal:∀z∈O1,criticalIter d b (H z)=H (criticalIter d a z):=by
    rintro _ ⟨z,hz,rfl⟩
    change criticalIter d b (G2 (G1.symm (G1 z)))=
      G2 (G1.symm (criticalIter d a (G1 z)))
    rw[G1.symm_apply_apply,←hConj1 z hz,G1.symm_apply_apply,hConj2 z hz]
  have hHy:∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ H z:=by
    rw[←hImg1]
    exact actual_globalized_hybrid_comparison_ae hG1 hG2 hHy1 hHy2
  have hm1:G1 m∈filledJuliaSet d a:=hImg1 ▸ mem_image_of_mem G1 hm
  have hm10:G1 m≠0:=fun he=>hm0 (G1.injective (he.trans hG10.symm))
  obtain ⟨«λ»,hLambdaArg,hLambdaArgP,hParam,hScale⟩:=actual_connected_hybrid_affine_on_fill hd ha hb hH' hH0
    hm1 hm10 hO1 hK1O1 hLocal hHy
  have he:«λ»*G1 m=G2 m:=by
    have h:=hScale (G1 m) hm1
    change G2 (G1.symm (G1 m))=«λ»*G1 m at h
    rw[G1.symm_apply_apply] at h
    exact h.symm
  have hMark2':Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) («λ»*a) 1) (𝓝[>]0) (𝓝 («λ»*G1 m)):=by
    rwa[←hParam,he]
  obtain ⟨hLambdaArg1,hPar⟩:=actual_affine_equivalent_normalized_mark_models_equal hd ha hLambdaArgP hMark1 hMark2'
  refine ⟨show a=b by rw[hParam,hPar],?_⟩
  intro z hz
  have h:=hScale (G1 z) (hImg1 ▸ mem_image_of_mem G1 hz)
  change G2 (G1.symm (G1 z))=«λ»*G1 z at h
  rw[G1.symm_apply_apply,hLambdaArg1,one_mul] at h
  exact h.symm

end GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
