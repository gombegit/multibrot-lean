/- Reconstructed genuine real Jacobian density and finite physical
area transport for smooth QR return pieces. -/
module
public import GeneralMultibrot.ActualPrimitiveQRLinearCore
public import GeneralMultibrot.ConformalMetricTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ActualPrimitivePseudoQR
namespace GeneralMultibrot.ActualPrimitivePseudoRealMetric

def realJacobianDensity (g:ℂ→ℂ)(z:ℂ):ℝ≥0∞:=ENNReal.ofReal |(fderiv ℝ g z).det|

theorem actual_qr_norm_sq_le_jacobian {g:ℂ→ℂ}{κ:ℝ}(hκ:0≤κ){z:ℂ}
    (h:QR κ (fderiv ℝ g z)):‖fderiv ℝ g z‖ₑ^2≤ENNReal.ofReal κ*realJacobianDensity g z:=by
  have h':‖fderiv ℝ g z‖^2≤κ*|(fderiv ℝ g z).det|:=
    h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hκ)
  simpa only[realJacobianDensity,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _) 2,←ENNReal.ofReal_mul hκ]
    using ENNReal.ofReal_le_ofReal h'

theorem actual_real_jacobian_area {g:ℂ→ℂ}{D:Set ℂ}
    (hD:MeasurableSet D)(hg:∀z∈D,DifferentiableAt ℝ g z)(hI:InjOn g D):
    ∫⁻ z in D,realJacobianDensity g z=volume (g '' D):=by
  simpa only[realJacobianDensity,lintegral_const,Measure.restrict_apply_univ,one_mul,mul_one] using
    (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD
      (fun z hz=>(hg z hz).hasFDerivAt.hasFDerivWithinAt) hI (fun _=>(1:ℝ≥0∞))).symm
end GeneralMultibrot.ActualPrimitivePseudoRealMetric
