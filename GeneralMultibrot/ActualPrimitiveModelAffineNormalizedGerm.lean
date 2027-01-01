/- Final actual normalized germ uniqueness from model tower
affinity: equality on literal filled model gives equality of
analytic returns near the critical anchor by accumulation
(connected nontrivial fill, no local connectivity). The finite
normalization rotation is removed by one actual close exterior
mark. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveModelTowerAffineLimit
public import GeneralMultibrot.ActualPrimitiveMatedNormalizedUniqueness
public import GeneralMultibrot.ActualJuliaConnectivity
public import GeneralMultibrot.ActualMainCenterStart
public import Mathlib.Topology.Perfect
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedNormalizedUniqueness
open GeneralMultibrot.ActualMotionQuasisymmetry
namespace GeneralMultibrot.ActualPrimitiveModelAffineNormalizedGerm
set_option maxHeartbeats 5500000

theorem actual_filled_model_nontrivial {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d):
    (filledJuliaSet d y).Nontrivial:=by
  have hZero:(0:ℂ)∈filledJuliaSet d y:=(mem_multibrotSet_iff_zero_mem_filled d y).1 hy
  by_cases he:y=0
  · subst y
    rw[actual_zero_filled_disk hd]
    exact ⟨0,mem_closedBall_self zero_le_one,1,by simp,zero_ne_one⟩
  · have hyK:y∈filledJuliaSet d y:=by
      have hh:criticalIter d y 0∈filledJuliaSet d y:=by
        change (0:ℂ) ∈ (criticalIter d y)⁻¹'filledJuliaSet d y
        rw[preimage_filledJuliaSet hd y];exact hZero
      simpa[criticalIter,zero_pow (by omega:d≠0)] using hh
    exact ⟨0,hZero,y,hyK,Ne.symm he⟩

/-- An affine same-model comparison fixes the two normalized
germs when it carries one true near-identity exterior mark.
Equality on the model fill supplies the analytic germ identity
without asking for the whole-plane returns to be defined. -/
theorem actual_model_affine_normalized_germ
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H₀ H₁ F:ℂ≃ₜℂ}{«λ»:ℂ}(hLambdaArg:«λ»≠0)
    (hAff:∀z,F z=«λ»*z+F 0)
    (hH₀:H₀ 0=0)(hH₁:H₁ 0=0)
    (hMatch:∀z∈filledJuliaSet d y,F (H₀ z)=H₁ z)
    {f g:ℂ→ℂ}(hf:Nrm d f)(hg:Nrm d g)
    (hfA:AnalyticAt ℂ f 0)(hgA:AnalyticAt ℂ g 0)
    (hConj₀:∀z∈filledJuliaSet d y,f (H₀ z)=H₀ (criticalIter d y z))
    (hConj₁:∀z∈filledJuliaSet d y,g (H₁ z)=H₁ (criticalIter d y z))
    {ε:ℝ}(hIso:∀ζ:ℂ,ζ∈ball (1:ℂ) ε→ζ^(d-1)=1→ζ=1)
    {q:ℂ}(hq:q≠0)(hMark:F q/q∈ball (1:ℂ) ε):
    (∀z,F z=z)∧f=ᶠ[𝓝 (0:ℂ)]g:=by
  let K:=filledJuliaSet d y
  let K₀:=H₀ ''K
  have h0:(0:ℂ)∈K:=(mem_multibrotSet_iff_zero_mem_filled d y).1 hy
  have h00:(0:ℂ)∈K₀:=⟨0,h0,hH₀⟩
  have hF0:F 0=0:=by simpa[hH₀,hH₁] using hMatch 0 h0
  have hScale (z:ℂ):F z=«λ»*z:=by rw[hAff,hF0,add_zero]
  have hKnon:K.Nontrivial:=actual_filled_model_nontrivial hd hy
  have hK₀non:K₀.Nontrivial:=by
    obtain ⟨x,hx,z,hz,hxz⟩:=hKnon
    exact ⟨H₀ x,mem_image_of_mem _ hx,H₀ z,mem_image_of_mem _ hz,H₀.injective.ne hxz⟩
  have hKconn:IsPreconnected K:=(connected_filledJulia_and_boundary hd hy).1.isPreconnected
  have hK₀conn:IsPreconnected K₀:=hKconn.image H₀ H₀.continuous.continuousOn
  have hAcc:AccPt (0:ℂ) (𝓟 K₀):=(hK₀conn.preperfect_of_nontrivial hK₀non) _ h00
  have hFreq:∃ᶠ z in 𝓝[≠] (0:ℂ),z∈K₀:=accPt_iff_frequently_nhdsNE.1 hAcc
  have hEq:∀z∈K₀,g («λ»*z)=«λ»*f z:=by
    rintro _ ⟨z,hz,rfl⟩
    have hfz:criticalIter d y z∈K:=by
      change z ∈ (criticalIter d y)⁻¹'filledJuliaSet d y
      rw[preimage_filledJuliaSet hd y];exact hz
    rw[←hScale,hMatch _ hz,hConj₁ _ hz,hConj₀ _ hz,←hScale,hMatch _ hfz]
  have hLeft:AnalyticAt ℂ (fun z=>g («λ»*z)) (0:ℂ):=by
    have hg':AnalyticAt ℂ g («λ»*0):=by simpa using hgA
    exact hg'.comp (analyticAt_const.mul analyticAt_id)
  have hRight:AnalyticAt ℂ (fun z=>«λ»*f z) (0:ℂ):=analyticAt_const.mul hfA
  have hNear:∀ᶠ z in 𝓝 (0:ℂ),g («λ»*z)=«λ»*f z:=
    (hLeft.frequently_eq_iff_eventually_eq hRight).1 (hFreq.mono fun z hz=>hEq z hz)
  have hPow:=actual_normalized_scale_root hd hf hg hLambdaArg hNear
  have hLambdaArgMark:«λ»∈ball (1:ℂ) ε:=by simpa[hScale,mul_div_cancel_right₀ _ hq] using hMark
  have hLambdaArg1:«λ»=1:=hIso «λ» hLambdaArgMark hPow
  refine ⟨fun z=>by rw[hScale,hLambdaArg1,one_mul],?_⟩
  exact hNear.mono fun z hz=>by simpa[hLambdaArg1] using hz.symm
end GeneralMultibrot.ActualPrimitiveModelAffineNormalizedGerm
