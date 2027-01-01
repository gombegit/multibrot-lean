/- Transfer the near-anchor outer Sys axis to the actual MIDDLE
of the physical parent ring, with exact negative integer lift.
The period-one Schwarz-Pick estimate controls vertical offset;
one common integer deck shift aligns the two middle points. -/
module
public import GeneralMultibrot.ActualOuterAxisRingTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
open GeneralMultibrot GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000

theorem actual_strip_axis_distance_exact {h:ℝ}(hh:0<h)
    {z w:ℂ}(hz:z.im=h/2)(hw:w.im=h/2):
    dd (cs h z) (cs h w)=π*|z.re-w.re|/h:=by
  have hzS:z∈S h:=⟨by rw[hz];positivity,by rw[hz];linarith⟩
  have hwS:w∈S h:=⟨by rw[hw];positivity,by rw[hw];linarith⟩
  rw[actual_strip_cs_dd hh hzS hwS]
  let u:=stripHp h hh z hzS
  let v:=stripHp h hh w hwS
  have hX:(π*z/h:ℂ).im=π/2:=by rw[div_ofReal_im,im_ofReal_mul,hz];field_simp
  have hY:(π*w/h:ℂ).im=π/2:=by rw[div_ofReal_im,im_ofReal_mul,hw];field_simp
  have hRe:u.re=v.re:=by
    change (exp (π*z/h)).re=(exp (π*w/h)).re
    rw[Complex.exp_re,Complex.exp_re,hX,hY,Real.cos_pi_div_two,mul_zero,mul_zero]
  rw[UpperHalfPlane.dist_of_re_eq hRe,Real.dist_eq]
  have hUi:u.im=Real.exp ((π*z/h:ℂ).re):=by
    change (exp (π*z/h)).im=_
    rw[Complex.exp_im,hX,Real.sin_pi_div_two,mul_one]
  have hVi:v.im=Real.exp ((π*w/h:ℂ).re):=by
    change (exp (π*w/h)).im=_
    rw[Complex.exp_im,hY,Real.sin_pi_div_two,mul_one]
  rw[hUi,hVi,Real.log_exp,Real.log_exp,div_ofReal_re,div_ofReal_re,re_ofReal_mul,re_ofReal_mul]
  have hEq:π*z.re/h-π*w.re/h=π*(z.re-w.re)/h:=by ring
  rw[hEq,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hh]


theorem actual_lifted_axis_distance_exact {P Q:ℂ→ℂ}{h:ℝ}(hh:0<h)
    (L:ActualLiftedEnd P Q h){z w:ℂ}(hz:z.im=h/2)(hw:w.im=h/2):
    dd (L.T' z) (L.T' w)=π*|z.re-w.re|/h:=by
  have hzS:z∈S h:=⟨by rw[hz];positivity,by rw[hz];linarith⟩
  have hwS:w∈S h:=⟨by rw[hw];positivity,by rw[hw];linarith⟩
  rw[actual_lifted_strip_exact_dd hh L hzS hwS,←actual_strip_cs_dd hh hzS hwS]
  exact actual_strip_axis_distance_exact hh hz hw

end GeneralMultibrot.ActualNormalizedFilledEnd
