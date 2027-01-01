module
public import GeneralMultibrot.ActualPrimitivePseudoQR
public import GeneralMultibrot.RigidityBeltrami
public import GeneralMultibrot.CanonicalQuadCore
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
namespace GeneralMultibrot.ActualPrimitiveQRPointwiseRatio
set_option maxHeartbeats 1500000

theorem actual_qr_nonzero_ratio {F:ℂ→ℂ}{κ:ℝ}{z:ℂ}(hκ:1≤κ)
    (hQR:QR κ (fderiv ℝ F z)) (hD:fderiv ℝ F z≠0):
    dz F z≠0∧‖dzbar F z/dz F z‖≤(κ-1)/(κ+1):=by
  have hB:=actual_qr_wirtinger_bound hκ hQR
  change ‖dzbar F z‖≤((κ-1)/(κ+1))*‖dz F z‖ at hB
  have hDz:dz F z≠0:=by
    intro h
    rw[h,norm_zero,mul_zero] at hB
    have hbar:dzbar F z=0:=norm_eq_zero.1 (le_antisymm hB (norm_nonneg _))
    apply hD
    ext v
    rw[fderiv_eq_wirtinger F z v,h,hbar]
    simp
  exact ⟨hDz,by rw[norm_div,div_le_iff₀ (norm_pos_iff.2 hDz)];exact hB⟩

/-- The exact inverse strip equation makes the actual derivative
nonzero. This elementary proof does not appeal to any topological
orientation or global analytic inverse. -/
theorem actual_inverse_strip_deriv_nonzero {h k:ℝ}{T R:ℂ→ℂ}
    (hT:DifferentiableOn ℝ T (S h)) (hR:DifferentiableOn ℝ R (S k))
    (hRm:MapsTo R (S k) (S h)) (hTR:∀z∈S k,T (R z)=z)
    {z:ℂ}(hz:z∈S k):fderiv ℝ R z≠0:=by
  have hD:= (hT.differentiableAt ((isOpen_S h).mem_nhds (hRm hz))).hasFDerivAt.comp z
    (hR.differentiableAt ((isOpen_S k).mem_nhds hz)).hasFDerivAt
  have hE:T∘R=ᶠ[𝓝 z]id:=eventually_of_mem ((isOpen_S k).mem_nhds hz) hTR
  have he: (fderiv ℝ T (R z)).comp (fderiv ℝ R z)=ContinuousLinearMap.id ℝ ℂ:=
    ((hD.congr_of_eventuallyEq hE.symm).unique (hasFDerivAt_id (𝕜:=ℝ) z))
  intro hn
  rw[hn,ContinuousLinearMap.comp_zero] at he
  have he':(0:ℂ)=1:=by simpa using congrArg (fun L:ℂ→L[ℝ]ℂ=>L 1) he
  exact zero_ne_one he'

/-- Positive real scaling before the inverse is conformal and
preserves its QR factor, including the original signed deck. -/
theorem actual_scaled_inverse_strip_ratio {h k κ:ℝ}{T R:ℂ→ℂ}
    (hκ:1≤κ) (hT:DifferentiableOn ℝ T (S h)) (hR:DifferentiableOn ℝ R (S k))
    (hRm:MapsTo R (S k) (S h)) (hTR:∀z∈S k,T (R z)=z)
    (hQR:∀z∈S k,QR κ (fderiv ℝ R z))
    {m:ℝ}(hm:0<m):
    let χ:ℂ→ℂ:=fun z=>R ((m:ℂ)*z)
    ∀z∈S (k/m),DifferentiableAt ℝ χ z∧dz χ z≠0∧
      ‖dzbar χ z/dz χ z‖≤(κ-1)/(κ+1):=by
  let A:ℂ→ℂ:=fun z=>(m:ℂ)*z
  let χ:=R∘A
  have hA:Differentiable ℂ A:=by unfold A;fun_prop
  change ∀z∈S (k/m),DifferentiableAt ℝ χ z∧dz χ z≠0∧‖dzbar χ z/dz χ z‖≤(κ-1)/(κ+1)
  intro z hz
  have hAz:A z∈S k:=by
    change 0<(A z).im∧(A z).im<k
    have hIm:(A z).im=m*z.im:=by simp[A,mul_im]
    rw[hIm]
    exact ⟨mul_pos hm hz.1,by simpa[mul_comm] using (lt_div_iff₀ hm).1 hz.2⟩
  have hRd:=hR.differentiableAt ((isOpen_S k).mem_nhds hAz)
  have hAd:=hA.restrictScalars ℝ z
  have hD:HasFDerivAt χ ((fderiv ℝ R (A z)).comp (fderiv ℝ A z)) z:=
    hRd.hasFDerivAt.comp _ hAd.hasFDerivAt
  have hAder:HasDerivAt A (m:ℂ) z:=by simpa[A] using ((hasDerivAt_id z).const_mul (m:ℂ))
  have hAL:∀v:ℂ,(fderiv ℝ A z) v=(m:ℂ)*v:=by
    intro v
    rw[hAder.hasFDerivAt.restrictScalars ℝ |>.fderiv]
    simp[mul_comm]
  have hAQR:QR 1 (fderiv ℝ A z):= QR_holo (a:=(m:ℂ)) hAL
  have hχQR:QR κ (fderiv ℝ χ z):=by rw[hD.fderiv];simpa using (hQR _ hAz).comp hAQR
  have hχD:fderiv ℝ χ z≠0:=by
    intro hn
    have hzN:=actual_inverse_strip_deriv_nonzero hT hR hRm hTR hAz
    apply hzN
    ext v
    have hv:=congrArg (fun L:ℂ→L[ℝ]ℂ=>L ((m:ℂ)⁻¹*v)) hn
    rw[hD.fderiv,ContinuousLinearMap.comp_apply,hAL] at hv
    have hmC:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
    simpa[mul_assoc,←mul_assoc (m:ℂ) _,mul_inv_cancel₀ hmC] using hv
  exact ⟨hD.differentiableAt,actual_qr_nonzero_ratio hκ hχQR hχD⟩
end GeneralMultibrot.ActualPrimitiveQRPointwiseRatio
