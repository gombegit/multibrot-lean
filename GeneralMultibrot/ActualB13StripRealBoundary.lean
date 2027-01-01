/- Degree-free real-axis boundary identity for the actual canonical
strip-to-disc coordinate. Reconstructed after rollback; verify afresh. -/
module
public import GeneralMultibrot.CanonicalStripAutomorphism
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalStripAutomorphism
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 800000

theorem actual_cs_real_continuous {h : ℝ} (x : ℝ) :
    ContinuousAt (cs h) (x : ℂ) := by
  have he : (π * (x : ℂ) / (h : ℂ)).im = 0 := by
    rw [div_ofReal_im, im_ofReal_mul, ofReal_im, mul_zero, zero_div]
  have him : (exp (π * (x : ℂ) / (h : ℂ))).im = 0 := by
    rw [Complex.exp_im, he, Real.sin_zero, mul_zero]
  have hne : exp (π * (x : ℂ) / (h : ℂ)) + I ≠ 0 := by
    intro e
    have H := congrArg Complex.im e
    rw [add_im, him, I_im, zero_add, zero_im] at H
    exact one_ne_zero H
  unfold cs
  fun_prop

theorem actual_cs_real_norm {h : ℝ} (x : ℝ) :
    ‖cs h (x : ℂ)‖ = 1 := by
  have he : (π * (x : ℂ) / (h : ℂ)).im = 0 := by
    rw [div_ofReal_im, im_ofReal_mul, ofReal_im, mul_zero, zero_div]
  have him : (exp (π * (x : ℂ) / (h : ℂ))).im = 0 := by
    rw [Complex.exp_im, he, Real.sin_zero, mul_zero]
  let w := exp (π * (x : ℂ) / (h : ℂ))
  have hw : w.im = 0 := him
  have hne : w + I ≠ 0 := by
    intro e
    have H := congrArg Complex.im e
    rw [add_im, hw, I_im, zero_add, zero_im] at H
    exact one_ne_zero H
  have H : ‖w - I‖ ^ 2 = ‖w + I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, I_re, I_im, hw]
    ring
  have H' : ‖w - I‖ = ‖w + I‖ := by nlinarith [norm_nonneg (w-I), norm_nonneg (w+I)]
  change ‖I * (w-I) / (w+I)‖ = 1
  rw [norm_div, norm_mul, norm_I, one_mul, H', div_self (norm_ne_zero_iff.2 hne)]

end GeneralMultibrot.ActualNormalizedFilledEnd
