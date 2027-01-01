/- Genuine Euclidean measured metric push through a real QR
immersion. The uniform distortion is paid once by the target
normalized area, not as an artificial length multiplier. Recovered
proof draft; fresh elaboration required. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoNormalizedMeasure
public import GeneralMultibrot.ActualPrimitiveQRInverseLinear
public import GeneralMultibrot.CoverPathWidthTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePseudoRealMetric
open GeneralMultibrot.ActualPrimitivePseudoNormalizedMeasure GeneralMultibrot.ActualPrimitiveQRInverseLinear
open GeneralMultibrot.HolomorphicImmersionArea GeneralMultibrot.LocalPathWidthTransfer
open GeneralMultibrot.GaloisMeasure GeneralMultibrot.CoverPathWidthTransfer
namespace GeneralMultibrot.ActualPrimitivePseudoQRMetricPush
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000

def realScale (Λ:ℝ)(g:ℂ→ℂ)(z:ℂ):ℝ≥0∞:=
  ENNReal.ofReal (Real.sqrt (|(fderiv ℝ g z).det|/Λ))

theorem realScale_measurable (Λ:ℝ)(g:ℂ→ℂ):Measurable (realScale Λ g):=
  (Real.continuous_sqrt.measurable.comp
    ((continuous_abs.measurable.comp ((ContinuousLinearMap.continuous_det (𝕜:=ℝ) (E:=ℂ)).measurable.comp
      (measurable_fderiv ℝ g))).div_const Λ)).ennreal_ofReal

theorem actual_realScale_sq {Λ:ℝ}(hΛ:0<Λ)(g:ℂ→ℂ)(z:ℂ):
    ENNReal.ofReal Λ*(realScale Λ g z)^2=realJacobianDensity g z:=by
  rw[realScale,←ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,Real.sq_sqrt
    (div_nonneg (abs_nonneg _) hΛ.le),←ENNReal.ofReal_mul hΛ.le,realJacobianDensity]
  congr 1
  field_simp

theorem actual_realScale_ne_zero {Λ:ℝ}(hΛ:0<Λ){g:ℂ→ℂ}{z:ℂ}
    (hD:(fderiv ℝ g z).det≠0):realScale Λ g z≠0:=
  (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (div_pos (abs_pos.2 hD) hΛ))).ne'

theorem actual_inverse_QR_scale {Λ:ℝ}(hΛ:0<Λ)(A:ℂ≃L[ℝ]ℂ)
    (hA:QR Λ (A:ℂ→L[ℝ]ℂ)):
    Real.sqrt (|(A:ℂ→L[ℝ]ℂ).det|/Λ)*‖(A.symm:ℂ→L[ℝ]ℂ)‖≤1:=by
  let L:ℂ→L[ℝ]ℂ:=A
  let R:ℂ→L[ℝ]ℂ:=A.symm
  have hC:L.comp R=ContinuousLinearMap.id ℝ ℂ:=by ext z;exact A.apply_symm_apply z
  have hD:L.det*R.det=1:=by
    calc
      _=(L.comp R).det:=by simp[ContinuousLinearMap.det,ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp]
      _=1:=by rw[hC];simp[ContinuousLinearMap.det]
  have hL0:L.det≠0:=fun h=>by rw[h,zero_mul] at hD;norm_num at hD
  have hL:0<L.det:=by
    have h:=show ‖L‖^2≤Λ*L.det from hA
    by_contra! hneg
    have hn:L.det<0:=lt_of_le_of_ne hneg hL0
    nlinarith[sq_nonneg ‖L‖,mul_neg_of_pos_of_neg hΛ hn]
  have hB:‖R‖^2≤Λ*R.det:=actual_inverse_QR hΛ A hA
  have hS:0≤Real.sqrt (|L.det|/Λ):=Real.sqrt_nonneg _
  have hS2:(Real.sqrt (|L.det|/Λ))^2=L.det/Λ:=by
    rw[abs_of_pos hL,Real.sq_sqrt (div_nonneg hL.le hΛ.le)]
  have he:(Real.sqrt (|L.det|/Λ)*‖R‖)^2≤1:=by
    calc
      _=(Real.sqrt (|L.det|/Λ))^2*‖R‖^2:=mul_pow _ _ _
      _≤(L.det/Λ)*(Λ*R.det):=by rw[hS2];exact mul_le_mul_of_nonneg_left hB (div_nonneg hL.le hΛ.le)
      _=1:=by rw[show L.det/Λ*(Λ*R.det)=L.det*R.det by field_simp];exact hD
  nlinarith [mul_nonneg hS (norm_nonneg R)]

/-- Actual real local immersion push with the exact normalized energy
and full pointwise scale domination. It applies without properness
or bounded multiplicity of the immersion. -/
theorem actual_explicit_QR_metric_push {U:Set ℂ}[PolishSpace U](hU:IsOpen U){g:ℂ→ℂ}
    (hG:DifferentiableOn ℝ g U)
    (hp:Continuous (fun z:U=>g z))(hl:locallyInjective (fun z:U=>g z))
    {Λ:ℝ}(hΛ:0<Λ)(hD:∀z∈U,(fderiv ℝ g z).det≠0)
    (r:U→ℝ≥0∞)(hr:Measurable r):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
      (∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))=∫⁻z:U,r z^2 ∂physicalArea U∧
      ∀z:U,r z≤ρ (g z)*realScale Λ g z:=by
  let p:U→ℂ:=fun z=>g z
  let w:U→ℝ≥0∞:=fun z=>realScale Λ g z
  have hw:Measurable w:=(realScale_measurable Λ g).comp measurable_subtype_coe
  have hw0(z:U):w z≠0:=actual_realScale_ne_zero hΛ (hD z z.2)
  have hwt(z:U):w z≠∞:=by simp[w,realScale]
  let σ:U→ℝ≥0∞:=fun z=>r z*(w z)⁻¹
  have hσ:Measurable σ:=hr.mul hw.inv
  have he(z:U):σ z*w z=r z:=by
    dsimp[σ]
    rw[mul_assoc,ENNReal.inv_mul_cancel (hw0 z) (hwt z),mul_one]
  let ρ:=squarePush p σ
  have hρ:Measurable ρ:=ENNReal.continuous_rpow_const.measurable.comp
    (local_fiber_measurable hp hl (hσ.pow_const 2))
  have hEnergy:(∫⁻z,ρ z^2) = ENNReal.ofReal Λ*∫⁻z:U,r z^2 ∂physicalArea U:=by
    calc
      (∫⁻z,ρ z^2)=∫⁻z:U,(σ z)^2 ∂localArea hp hl volume:=by
        simp only[ρ,squarePush_sq]
        exact local_integral_fiber hp hl volume (hσ.pow_const 2)
      _=∫⁻z:U,realJacobianDensity g z*(σ z)^2 ∂physicalArea U:=by
        rw[real_sheet_area_eq_jacobian hU hG hp hl]
        exact lintegral_withDensity_eq_lintegral_mul _ ((realJacobianDensity_measurable g).comp measurable_subtype_coe) (hσ.pow_const 2)
      _=∫⁻z:U,ENNReal.ofReal Λ*r z^2 ∂physicalArea U:=by
        apply lintegral_congr
        intro z
        rw[←actual_realScale_sq hΛ g z,mul_assoc,mul_comm ((realScale Λ g z)^2) ((σ z)^2),←mul_pow]
        exact congrArg (fun x=>ENNReal.ofReal Λ*x^2) (he z)
      _=_:=by rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ⟨ρ,hρ,?_,fun z=>?_⟩
  · rw[lintegral_smul_measure,smul_eq_mul,hEnergy,←mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hΛ).ne' ENNReal.ofReal_ne_top,one_mul]
  · rw[←he z]
    exact mul_le_mul_left (local_le_squarePush σ z) _

end GeneralMultibrot.ActualPrimitivePseudoQRMetricPush
