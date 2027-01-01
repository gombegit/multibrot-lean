/- Literal orientation-independent smooth strip distortion. The
signed deck is calibrated by the physical local degree; reflecting a
coordinate does not change its true metric dilatation. -/
module
public import GeneralMultibrot.ActualPrimitiveSmoothStripQR
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePseudoRealMetric
open GeneralMultibrot.ActualPrimitiveSmoothStripQR
open GeneralMultibrot.FoliatedRectangleFlow (sq_lintegral_mul_le)
namespace GeneralMultibrot.ActualPrimitiveSignedStripQR
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3600000

def AbsQR(κ:ℝ)(A:ℂ→L[ℝ]ℂ):Prop:=‖A‖^2≤κ*|A.det|

theorem qr_abs {κ:ℝ}(hκ:0≤κ){A:ℂ→L[ℝ]ℂ}(h:QR κ A):AbsQR κ A:=
  h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hκ)

theorem AbsQR.comp {κ κ':ℝ}{A B:ℂ→L[ℝ]ℂ}(hκ:0≤κ)(hκ':0≤κ')
    (hA:AbsQR κ A)(hB:AbsQR κ' B):AbsQR (κ*κ') (A.comp B):=by
  unfold AbsQR at *
  have h1:(A.comp B).det=A.det*B.det:=by simp[ContinuousLinearMap.det,ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp]
  calc
    ‖A.comp B‖^2≤(‖A‖*‖B‖)^2:=by gcongr;exact A.opNorm_comp_le B
    _=‖A‖^2*‖B‖^2:=by ring
    _≤(κ*|A.det|)*(κ'*|B.det|):=mul_le_mul hA hB (by positivity) (by positivity)
    _=_:=by rw[h1,abs_mul];ring

theorem actual_absQR_norm_sq_le_jacobian {g:ℂ→ℂ}{κ:ℝ}(hκ:0≤κ){z:ℂ}(h:AbsQR κ (fderiv ℝ g z)):
    ‖fderiv ℝ g z‖ₑ^2≤ENNReal.ofReal κ*realJacobianDensity g z:=by
  simpa only[realJacobianDensity,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _) 2,←ENNReal.ofReal_mul hκ]
    using ENNReal.ofReal_le_ofReal (show ‖fderiv ℝ g z‖^2≤κ*|(fderiv ℝ g z).det| from h)

theorem absQR_conj:AbsQR 1 (Complex.conjCLE:ℂ→L[ℝ]ℂ):=by
  unfold AbsQR
  have hn:‖(Complex.conjCLE:ℂ→L[ℝ]ℂ)‖≤1:=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z=>by simp)
  rw[det_eq]
  simp
  nlinarith [norm_nonneg (Complex.conjCLE:ℂ→L[ℝ]ℂ)]

theorem actual_smooth_absQR_strip_height {h k κ:ℝ}(hh:0<h)(hk:0<k)(hκ:0≤κ)
    {T:ℂ→ℂ}(hT:ContDiffOn ℝ 1 T (S h))(hI:InjOn T (S h))(hMap:MapsTo T (S h) (S k))
    (hDeck:∀z∈S h,T (z+1)=T z+1)(hQR:∀z∈S h,AbsQR κ (fderiv ℝ T z)):
    h≤κ*k:=by
  let B:=fundamentalBandQR 0 h
  let G:=fun z:ℂ=>‖fderiv ℝ T z‖ₑ
  have hG:Measurable G:=(measurable_fderiv ℝ T).enorm
  have hBm:MeasurableSet B:=fundamentalBandQR_meas 0 h
  have hBS:B⊆S h:=actual_fundamental_band_sub h
  have hL:ENNReal.ofReal h≤∫⁻z in B,G z:=by
    rw[←fundamentalBandQR_fubini 0 h hG]
    have h:=setLIntegral_mono' (μ:=volume) measurableSet_Ioo
      (fun y hy=>actual_periodic_line_norm hT hDeck hy)
    rw[setLIntegral_const,one_mul,Real.volume_Ioo,sub_zero] at h
    exact h
  have hJac:∫⁻z in B,realJacobianDensity T z=volume (T '' B):=by
    have hD:∀z∈B,HasFDerivWithinAt T (fderiv ℝ T z) B z:=fun z hz=>
      ((hT.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_S h).mem_nhds (hBS hz))).hasFDerivAt.hasFDerivWithinAt
    simpa only[realJacobianDensity,lintegral_const,Measure.restrict_apply_univ,one_mul,mul_one] using
      (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hBm hD (hI.mono hBS) (fun _=> (1:ℝ≥0∞))).symm
  have hArea:∫⁻z in B,(G z)^2≤ENNReal.ofReal κ*ENNReal.ofReal k:=by
    calc
      _≤∫⁻z in B,ENNReal.ofReal κ*realJacobianDensity T z:=lintegral_mono_ae
        ((ae_restrict_iff' hBm).2 (Eventually.of_forall fun z hz=>actual_absQR_norm_sq_le_jacobian hκ (hQR z (hBS hz))))
      _=ENNReal.ofReal κ*volume (T '' B):=by rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hJac]
      _≤_:=by gcongr;exact actual_fundamental_image_area hT.continuousOn hI hMap hDeck
  have hCS:=sq_lintegral_mul_le (volume.restrict B) (measurable_const (a:=(1:ℝ≥0∞))) hG
  simp only[one_mul,one_pow,lintegral_const,Measure.restrict_apply_univ] at hCS
  have hBV:volume B=ENNReal.ofReal h:=by rw[show B=fundamentalBandQR 0 h from rfl,fundamentalBandQR_volume,sub_zero]
  rw[hBV] at hCS
  have hE:(ENNReal.ofReal h)^2≤ENNReal.ofReal h*(ENNReal.ofReal κ*ENNReal.ofReal k):=
    (pow_le_pow_left' hL 2).trans (hCS.trans (by gcongr))
  rw[←ENNReal.ofReal_pow hh.le,←ENNReal.ofReal_mul hκ,←ENNReal.ofReal_mul hh.le] at hE
  have hre: h^2≤h*(κ*k):=(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hE
  nlinarith
end GeneralMultibrot.ActualPrimitiveSignedStripQR
