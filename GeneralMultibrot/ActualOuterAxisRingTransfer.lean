/- Transfer the near-anchor outer Sys axis to the actual MIDDLE
of the physical parent ring, with exact negative integer lift.
The period-one Schwarz-Pick estimate controls vertical offset;
one common integer deck shift aligns the two middle points. -/
module
public import GeneralMultibrot.ActualLiftedDeckNearAxis
public import GeneralMultibrot.ActualLiftedStripHyperbolicMetric
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
open GeneralMultibrot GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000

theorem actual_strip_axis_distance {h m:ℝ}(hm:0<m)(hmh:m≤h)
    {z w:ℂ}(hz:z.im=h/2)(hw:w.im=h/2):
    dd (cs h z) (cs h w)≤π*|z.re-w.re|/m:=by
  have hh:=hm.trans_le hmh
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
  exact div_le_div_of_nonneg_left (by positivity) hm hmh

theorem actual_lifted_strip_translate_isometry {P Q:ℂ→ℂ}{h:ℝ}(hh:0<h)
    (L:ActualLiftedEnd P Q h){z w:ℂ}(hz:z∈S h)(hw:w∈S h)(n:ℤ):
    dd (L.T' (z+n)) (L.T' (w+n))=dd (L.T' z) (L.T' w):=by
  let F:ℂ→ℂ:=fun u=>L.T' (L.T u+n)
  let G:ℂ→ℂ:=fun u=>L.T' (L.T u-n)
  have hFm:MapsTo F (ball 0 1) (ball 0 1):=fun u hu=>L.maps' (add_mem (L.maps hu) n)
  have hGm:MapsTo G (ball 0 1) (ball 0 1):=fun u hu=>L.maps' (by simpa[sub_eq_add_neg] using add_mem (L.maps hu) (-n))
  have hFd:DifferentiableOn ℂ F (ball 0 1):=L.diff'.comp (L.diff.add_const _) (fun u hu=>add_mem (L.maps hu) n)
  have hGd:DifferentiableOn ℂ G (ball 0 1):=L.diff'.comp (L.diff.sub_const _)
    (fun u hu=>by simpa[sub_eq_add_neg] using add_mem (L.maps hu) (-n))
  have hnz:z+n∈S h:=add_mem hz n
  have hnw:w+n∈S h:=add_mem hw n
  have H₁:=dd_map hFd hFm (mem_ball_zero_iff.1 (L.maps' hz)) (mem_ball_zero_iff.1 (L.maps' hw))
  have H₂:=dd_map hGd hGm (mem_ball_zero_iff.1 (L.maps' hnz)) (mem_ball_zero_iff.1 (L.maps' hnw))
  change dd (L.T' (L.T (L.T' z)+n)) (L.T' (L.T (L.T' w)+n))≤_ at H₁
  rw[L.right _ hz,L.right _ hw] at H₁
  change dd (L.T' (L.T (L.T' (z+n))-n)) (L.T' (L.T (L.T' (w+n))-n))≤_ at H₂
  rw[L.right _ hnz,L.right _ hnw,add_sub_cancel_right,add_sub_cancel_right] at H₂
  exact le_antisymm H₁ H₂

theorem actual_outer_axis_to_ring_middle {m₀ H₀ mR C:ℝ}
    (hm₀:0<m₀)(hH₀:0<H₀)(hmR:0<mR)(hC:0≤C):
    ∃B:ℝ,0<B∧∀{P Q:ℂ→ℂ}{h k:ℝ}(hmh:m₀≤h)(hhH:h≤H₀)(hMk:mR≤k)
      (L:ActualLiftedEnd P Q h){Λ:ℂ→ℂ}
      (hΛd:DifferentiableOn ℂ Λ (S k))(hΛm:MapsTo Λ (S k) (S h))
      (hΛp:∀z∈S k,Λ (z+1)=Λ z-1)
      {w:ℂ}(hw:w∈S h)(hwIm:w.im=h/2)(hwC:dd 0 (L.T' w)≤C),
      ∃z∈S k,z.im=k/2∧dd 0 (L.T' (Λ z))<B:=by
  let M:=π/mR
  have hM:0≤M:=by dsimp[M];positivity
  obtain ⟨D,hD,hNear⟩:=actual_lifted_deck_near_axis hH₀ hM
  refine ⟨C+D+π/m₀+1,by positivity,?_⟩
  intro P Q h k hmh hhH hMk L Λ hΛd hΛm hΛp w hw hwIm hwC
  have hh:=hm₀.trans_le hmh
  have hk:=hmR.trans_le hMk
  let z₀:ℂ:=(k/2:ℝ)*I
  have hz₀:z₀∈S k:=by simp[z₀,S,hk]
  have hz₀Im:z₀.im=k/2:=by simp[z₀,mul_im]
  have hz₁:z₀-1∈S k:=by simpa[sub_eq_add_neg] using add_mem hz₀ (-1)
  have hz₁Im:(z₀-1).im=k/2:=by simpa using hz₀Im
  have hΛneg:∀z∈S k,Λ (z-1)=Λ z+1:=by
    intro z hz
    have z':z-1∈S k:=by simpa[sub_eq_add_neg] using add_mem hz (-1)
    have H:=hΛp _ z'
    rw[sub_add_cancel] at H
    linear_combination -H
  let g:=L.T'∘Λ∘ds k
  have hgd:DifferentiableOn ℂ g (ball 0 1):=
    L.diff'.comp (hΛd.comp (ds_diff k) (fun u hu=>ds_mem hk hu)) (fun u hu=>hΛm (ds_mem hk hu))
  have hgm:MapsTo g (ball 0 1) (ball 0 1):=fun u hu=>L.maps' (hΛm (ds_mem hk hu))
  have hDD:=dd_map hgd hgm (mem_ball_zero_iff.1 (cs_mem hk hz₀)) (mem_ball_zero_iff.1 (cs_mem hk hz₁))
  change dd (L.T' (Λ (ds k (cs k z₀)))) (L.T' (Λ (ds k (cs k (z₀-1)))))≤_ at hDD
  rw[ds_cs hk hz₀,ds_cs hk hz₁,hΛneg _ hz₀] at hDD
  have hBdd:=actual_strip_axis_distance hmR hMk hz₀Im hz₁Im
  have hRe:z₀.re-(z₀-1).re=1:=by simp[sub_re]
  rw[hRe,abs_one,mul_one] at hBdd
  obtain ⟨v,hv,hvIm,hLv⟩:=hNear hh hhH L (hΛm hz₀) (hDD.trans hBdd)
  let n:ℤ:=⌊w.re-v.re⌋
  have hn:|w.re-(v+(n:ℂ)).re|≤1:=by
    have h1:=Int.floor_le (w.re-v.re)
    have h2:=Int.lt_floor_add_one (w.re-v.re)
    change |w.re-(v.re+(n:ℝ))|≤1
    rw[abs_le]
    dsimp[n]
    constructor <;> linarith
  have hTrans:∀n:ℤ,∀z∈S k,Λ (z+n)=Λ z-n:=by
    intro n z hz
    have H:=actual_peripheral_lift_int_shift (T:=Λ) (e:=(-1:ℤ))
      (fun z hz=>by simpa[sub_eq_add_neg] using hΛp z hz) z hz n
    simpa[sub_eq_add_neg] using H
  let z:=z₀-(n:ℂ)
  have hz:z∈S k:=by simpa[z,sub_eq_add_neg] using add_mem hz₀ (-n)
  have hzIm:z.im=k/2:=by simp[z,sub_im,hz₀Im]
  have hvn:v+(n:ℂ)∈S h:=add_mem hv n
  have hvnIm:(v+(n:ℂ)).im=h/2:=by simpa using hvIm
  have hSame:Λ z=Λ z₀+n:=by
    dsimp[z]
    rw[sub_eq_add_neg,show -(n:ℂ)=((-n:ℤ):ℂ) by simp,hTrans (-n) _ hz₀]
    push_cast
    ring
  have H₁:dd (L.T' (Λ z)) (L.T' (v+n))≤D:=by
    rw[hSame,actual_lifted_strip_translate_isometry hh L (hΛm hz₀) hv n]
    exact hLv
  have H₂:dd (L.T' w) (L.T' (v+n))≤π/m₀:=by
    have H:=actual_strip_axis_distance hm₀ hmh hwIm hvnIm
    have hEq:(dd (L.T' w) (L.T' (v+n)))=dd (cs h w) (cs h (v+n)):=by
      rw[actual_lifted_strip_exact_dd hh L hw hvn,actual_strip_cs_dd hh hw hvn]
    rw[hEq]
    exact H.trans (div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hn Real.pi_pos.le) hm₀.le)
  have hD₁:=dd_tri (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (L.maps' hw)) (mem_ball_zero_iff.1 (L.maps' hvn))
  have hD₂:=dd_tri (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (L.maps' hvn)) (mem_ball_zero_iff.1 (L.maps' (hΛm hz)))
  rw[dd_comm (L.T' (v+n)) (L.T' (Λ z))] at hD₂
  exact ⟨z,hz,hzIm,by linarith⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
