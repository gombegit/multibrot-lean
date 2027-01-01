/- In two real dimensions the determinant controls the inverse norm
with exactly the same quasiconformal distortion. No factor per
iterate is introduced by the local inverse branch. -/
module
public import GeneralMultibrot.ActualPrimitiveQRLinearCore
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped ComplexConjugate
open GeneralMultibrot.ActualPrimitivePseudoQR
namespace GeneralMultibrot.ActualPrimitiveQRInverseLinear
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

theorem actual_det_area_identity (A:ℂ→L[ℝ]ℂ)(z:ℂ):
    (conj (A z)*A (I*z)).im=A.det*‖z‖^2:=by
  let x:=z.re
  let y:=z.im
  have hz:z=(x:ℂ)+(y:ℂ)*I:=by simp[x,y,Complex.re_add_im]
  have hAz:A z=x • A 1+y • A I:=by
    have he:z=x • (1:ℂ)+y • I:=by simpa[Complex.real_smul] using hz
    rw[he]
    rw[map_add,map_smul,map_smul]
  have hAIz:A (I*z)=(-y) • A 1+x • A I:=by
    have he:I*z=((-y):ℂ)+((x:ℝ):ℂ)*I:=by
      apply Complex.ext <;> simp[x,y,Complex.mul_re,Complex.mul_im]
    have he':I*z=(-y) • (1:ℂ)+x • I:=by simpa[Complex.real_smul] using he
    rw[he']
    rw[map_add,map_smul,map_smul]
  rw[hAz,hAIz,det_eq,Complex.sq_norm,Complex.normSq_apply]
  simp[Complex.mul_im,Complex.mul_re,x,y] <;> ring

theorem actual_inverse_QR {κ:ℝ}(hκ:0<κ)(A:ℂ≃L[ℝ]ℂ)
    (hA:QR κ (A:ℂ→L[ℝ]ℂ)):QR κ (A.symm:ℂ→L[ℝ]ℂ):=by
  let L:ℂ→L[ℝ]ℂ:=A
  let R:ℂ→L[ℝ]ℂ:=A.symm
  have hC:L.comp R=ContinuousLinearMap.id ℝ ℂ:=by ext z;exact A.apply_symm_apply z
  have hD:L.det*R.det=1:=by
    calc
      _=(L.comp R).det:=by simp[ContinuousLinearMap.det,ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp]
      _=1:=by rw[hC];simp[ContinuousLinearMap.det]
  have hD0:0<L.det:=by
    have hN:L.det≠0:=fun h=>by rw[h,zero_mul] at hD;norm_num at hD
    have hNon:0≤L.det:=by
      by_contra! hn
      have hh:‖L‖^2≤κ*L.det:=hA
      nlinarith [sq_nonneg ‖L‖,mul_neg_of_pos_of_neg hκ hn]
    exact lt_of_le_of_ne hNon hN.symm
  have hB:‖R‖≤‖L‖/L.det:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) hD0.le)
    intro w
    let z:=A.symm w
    have hIz:‖I*z‖=‖z‖:=by simp[norm_mul]
    have hLz:L z=w:=A.apply_symm_apply _
    have hRz:R w=z:=rfl
    by_cases hz:z=0
    · rw[hRz,hz,norm_zero];positivity
    have hzP:0<‖z‖:=norm_pos_iff.2 hz
    have hEq:=actual_det_area_identity L z
    have hArea:L.det*‖z‖^2≤‖w‖*‖L‖*‖z‖:=by
      calc
        _=(conj (L z)*L (I*z)).im:=hEq.symm
        _≤‖conj (L z)*L (I*z)‖:=(le_abs_self _).trans (abs_im_le_norm _)
        _=‖w‖*‖L (I*z)‖:=by rw[norm_mul,norm_conj,hLz]
        _≤‖w‖*(‖L‖*‖z‖):=mul_le_mul_of_nonneg_left
          (by rw[←hIz];exact L.le_opNorm _) (norm_nonneg _)
        _=_:=by ring
    rw[hRz,show (‖L‖/L.det)*‖w‖=‖L‖*‖w‖/L.det by ring]
    apply (le_div_iff₀ hD0).2
    have hD':L.det*‖z‖≤‖w‖*‖L‖:=by
      apply (mul_le_mul_iff_right₀ hzP).1
      nlinarith
    nlinarith
  unfold QR at hA ⊢
  change ‖R‖^2≤κ*R.det
  have hB2:=pow_le_pow_left₀ (norm_nonneg R) hB 2
  have hEq:R.det=1/L.det:=by apply (eq_div_iff hD0.ne').2;nlinarith
  calc
    _≤(‖L‖/L.det)^2:=hB2
    _=‖L‖^2/L.det^2:=by ring
    _≤(κ*L.det)/L.det^2:=div_le_div_of_nonneg_right hA (sq_nonneg _)
    _=κ*R.det:=by rw[hEq];field_simp [hD0.ne'] <;> ring
end GeneralMultibrot.ActualPrimitiveQRInverseLinear
