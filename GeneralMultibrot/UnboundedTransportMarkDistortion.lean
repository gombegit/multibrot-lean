/- Degree-free physical omitted-point comparison for actual conformal
basin charts. The estimate is uniform even near the chart boundary.
This proves the analytic part of source Transport122 marks_dist. -/
module
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedTransportMarkDistortion
set_option maxHeartbeats 900000

theorem omitted_point_growth {F:ℂ→ℂ}
    (hF:DifferentiableOn ℂ F (ball 0 1))(hi:InjOn F (ball 0 1))
    (h0:∀z∈ball (0:ℂ) 1,F z≠0)
    {r:ℝ}(hr:r<1){z:ℂ}(hz:‖z‖≤r):
    ‖F z‖≤(4/(1-r)^2)*‖F 0‖:=by
  have hz1:‖z‖<1:=hz.trans_lt hr
  have hQuarter:‖deriv F 0‖/4≤‖F 0‖:=by
    by_contra! h
    obtain ⟨b,hb,hb0⟩:=KoebeQuarter.quarter hF hi
      (show (0:ℂ)∈ball (F 0) (‖deriv F 0‖/4) by simpa [mem_ball,dist_eq_norm] using h)
    exact h0 b hb hb0
  have hG:=UnboundedKoebeGrowth.growth hF hi hz1
  have hTri:‖F z‖≤‖F z-F 0‖+‖F 0‖:=by
    simpa only [sub_add_cancel] using norm_add_le (F z-F 0) (F 0)
  have hpos:0<(1-‖z‖)^2:=pow_pos (by linarith) _
  have hder:‖deriv F 0‖≤4*‖F 0‖:=by linarith
  have hG1:(‖F z‖-‖F 0‖)*(1-‖z‖)^2≤4*‖F 0‖*‖z‖:=by
    calc _≤‖F z-F 0‖*(1-‖z‖)^2:=mul_le_mul_of_nonneg_right (by linarith) hpos.le
      _≤‖deriv F 0‖*‖z‖:=(le_div_iff₀ hpos).1 hG
      _≤_:=mul_le_mul_of_nonneg_right hder (norm_nonneg _)
  have hpoly:(1-‖z‖)^2+4*‖z‖≤4:=by nlinarith [mul_nonneg (norm_nonneg z) (show 0≤1-‖z‖ by linarith)]
  have hq:(‖F z‖)*((1-‖z‖)^2)≤4*‖F 0‖:=by
    nlinarith [mul_le_mul_of_nonneg_left hpoly (norm_nonneg (F 0))]
  have hr2:0<(1-r)^2:=pow_pos (by linarith) _
  have hD:(1-r)^2≤(1-‖z‖)^2:=pow_le_pow_left₀ (by linarith) (by linarith) _
  have hfin:= (le_div_iff₀ hr2).2 ((mul_le_mul_of_nonneg_left hD (norm_nonneg (F z))).trans hq)
  convert hfin using 1 <;> ring

theorem omitted_point_comparison {F:ℂ→ℂ} (hF:DifferentiableOn ℂ F (ball 0 1))
    (hi:InjOn F (ball 0 1)){a:ℂ}(h0:∀z∈ball (0:ℂ) 1,F z≠a)
    {r:ℝ}(hr:r<1){z:ℂ}(hz:‖z‖≤r):
    ‖F z-a‖≤(4/(1-r)^2)*‖F 0-a‖∧
    ‖F 0-a‖≤(4/(1-r)^2)*‖F z-a‖:=by
  let Q:ℂ→ℂ:=fun t=>F t-a
  have hQ:DifferentiableOn ℂ Q (ball 0 1):=hF.sub_const a
  have hQ1:InjOn Q (ball 0 1):=fun x hx y hy hxy=>hi hx hy (sub_left_injective hxy)
  have hQ0:∀t∈ball (0:ℂ) 1,Q t≠0:=fun t ht=>sub_ne_zero.2 (h0 t ht)
  refine ⟨omitted_point_growth hQ hQ1 hQ0 hr hz,?_⟩
  let R:ℂ→ℂ:=fun t=>(Q t)⁻¹
  have hR:DifferentiableOn ℂ R (ball 0 1):=hQ.inv hQ0
  have hRi:InjOn R (ball 0 1):=fun x hx y hy hxy=>hQ1 hx hy (inv_injective hxy)
  have hR0:∀t∈ball (0:ℂ) 1,R t≠0:=fun t ht=>inv_ne_zero (hQ0 t ht)
  have hG:=omitted_point_growth hR hRi hR0 hr hz
  change ‖(Q z)⁻¹‖≤(4/(1-r)^2)*‖(Q 0)⁻¹‖ at hG
  rw [norm_inv,norm_inv] at hG
  have hAz:0<‖Q z‖:=norm_pos_iff.2 (hQ0 z (mem_ball_zero_iff.2 (hz.trans_lt hr)))
  have hA0:0<‖Q 0‖:=norm_pos_iff.2 (hQ0 0 (mem_ball_self one_pos))
  change ‖Q 0‖≤(4/(1-r)^2)*‖Q z‖
  have h:=mul_le_mul_of_nonneg_right hG (by positivity:0≤‖Q z‖*‖Q 0‖)
  calc ‖Q 0‖=‖Q z‖⁻¹*(‖Q z‖*‖Q 0‖):=by field_simp
    _≤_:=h
    _=_:=by field_simp

theorem two_marks_comparison {F:ℂ→ℂ} (hF:DifferentiableOn ℂ F (ball 0 1))
    (hi:InjOn F (ball 0 1)){a:ℂ}(h0:∀z∈ball (0:ℂ) 1,F z≠a)
    {r:ℝ}(hr:r<1){x y:ℂ}(hx:‖x‖≤r)(hy:‖y‖≤r):
    (1-r)^4/16*‖F x-a‖≤‖F y-a‖:=by
  have hh:‖F x-a‖≤(4/(1-r)^2)*((4/(1-r)^2)*‖F y-a‖):=
    (omitted_point_comparison hF hi h0 hr hx).1.trans
      (mul_le_mul_of_nonneg_left (omitted_point_comparison hF hi h0 hr hy).2 (by positivity))
  have hpos:0<1-r:=by linarith
  calc (1-r)^4/16*‖F x-a‖≤(1-r)^4/16*((4/(1-r)^2)*((4/(1-r)^2)*‖F y-a‖)):=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _=_:=by field_simp <;> ring
end GeneralMultibrot.UnboundedTransportMarkDistortion
