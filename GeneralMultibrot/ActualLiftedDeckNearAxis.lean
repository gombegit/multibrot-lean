/- Bounded displacement by the literal positive deck turn of the
marked strip places a genuine lifted point near its true middle
line. Degree and period do not enter other than the uniform height
upper bound. The exact strip metric and actual upper-half-plane axis
estimate replace an assumed geodesic model. -/
module
public import GeneralMultibrot.ActualLiftedStripHyperbolicMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
open GeneralMultibrot GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_lifted_deck_near_axis {H C:ℝ}(hH:0<H)(hC:0≤C):
    ∃B:ℝ,0≤B∧∀{P Q:ℂ→ℂ}{h:ℝ}(hh:0<h)(hhH:h≤H)
      (L:ActualLiftedEnd P Q h){z:ℂ}(hz:z∈S h),
      dd (L.T' z) (L.T' (z+1))≤C→
      ∃w∈S h,w.im=h/2∧dd (L.T' z) (L.T' w)≤B:=by
  let δ:=Real.exp (π/H)-1
  have hδ:0<δ:=sub_pos.2 (Real.one_lt_exp_iff.2 (div_pos Real.pi_pos hH))
  let B:=2*Real.arsinh ((1+δ)/δ*Real.sinh (C/2))
  have hB:0≤B:=by
    dsimp[B]
    exact mul_nonneg (by norm_num) (Real.arsinh_nonneg_iff.2
      (mul_nonneg (by positivity) (Real.sinh_nonneg_iff.2 (by positivity))))
  refine ⟨B,hB,?_⟩
  intro P Q h hh hhH L z hz hD
  have hz1:z+1∈S h:=by simpa [S] using hz
  let u:=stripHp h hh z hz
  let τ:=Real.exp (π/h)
  have hτ:1+δ≤τ:=by
    dsimp[δ,τ]
    have h:=Real.exp_le_exp.2 (div_le_div_of_nonneg_left Real.pi_pos.le hh hhH)
    linarith
  have hτ0:0<τ:=Real.exp_pos _
  have huEq:stripHp h hh (z+1) hz1=realDilation τ hτ0 u:=by
    apply UpperHalfPlane.ext
    change exp (π*(z+1)/h)=(τ:ℂ)*exp (π*z/h)
    rw [show π*(z+1)/h=π/h+π*z/h by ring,exp_add,show (τ:ℂ)=exp ((π:ℂ)/h) by
      unfold τ; rw [←ofReal_div,←ofReal_exp]]
  have hDist:dist u (realDilation τ hτ0 u)≤C:=by
    rw [←huEq,←actual_lifted_strip_exact_dd hh L hz hz1]
    exact hD
  have hNear:=actual_geodesic_axis_near hδ hC hτ u hDist
  let w:ℂ:=(h/π*Real.log u.im:ℝ)+(h/2:ℝ)*I
  have hwIm:w.im=h/2:=by simp [w,mul_im]
  have hw:w∈S h:=by
    exact ⟨by rw [hwIm];positivity,by rw [hwIm];linarith⟩
  have hwHp:stripHp h hh w hw=imaginaryAxisAt u:=by
    apply UpperHalfPlane.ext
    change exp (π*w/h)=(u.im:ℂ)*I
    have hArg:π*w/h=(Real.log u.im:ℂ)+π/2*I:=by
      dsimp[w]
      push_cast
      field_simp [hh.ne',Real.pi_ne_zero]
    rw [hArg,exp_add,←Complex.ofReal_exp,Real.exp_log u.im_pos]
    congr 1
    simpa using Complex.exp_pi_div_two_mul_I
  refine ⟨w,hw,hwIm,?_⟩
  rw [actual_lifted_strip_exact_dd hh L hz hw,hwHp]
  exact hNear

end GeneralMultibrot.ActualNormalizedFilledEnd
