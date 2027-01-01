/- Uniform low-end control of an actual outer half-funnel in
normalized disk coordinates. The maximum principle gives the
relative strip height and hence a true compact radius for the
entire physical middle, not only one distinguished lift. -/
module
public import GeneralMultibrot.ActualOuterDiskHeight
public import GeneralMultibrot.ActualPrimitiveStripRelativeHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitiveStripRelativeHeight
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_strip_low_ratio {h k:ℝ}(hh:0<h)(hk:0<k){T:ℂ→ℂ}
    (Td:DifferentiableOn ℂ T (S h))(Tm:MapsTo T (S h) (S k))
    (hLow:∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η):
    ∀z∈S h,(T z).im/k≤z.im/h:=by
  let f:ℂ→ℂ:=fun z=>T z/(k:ℂ)
  have hfd:DifferentiableOn ℂ f (S h):=Td.div_const _
  have h1:∀z∈S h,(f z).im≤1:=by
    intro z hz
    dsimp[f]
    rw [Complex.div_ofReal_im]
    exact (div_le_one hk).2 (Tm hz).2.le
  have h0:∀x:ℝ,Tendsto (fun z=>(f z).im) (𝓝[S h] (x:ℂ)) (𝓝 0):=by
    intro x
    apply Metric.tendsto_nhds.2
    intro η hη
    obtain ⟨δ,hδ,H⟩:=hLow (η*k) (mul_pos hη hk)
    have hev:∀ᶠ z:ℂ in 𝓝[S h] (x:ℂ),z.im<δ:=
      (continuous_im.continuousAt.eventually_lt_const (by simpa using hδ)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev,self_mem_nhdsWithin] with z hz hS
    rw [Real.dist_eq,sub_zero,show (f z).im=(T z).im/k by dsimp[f];rw [Complex.div_ofReal_im],
      abs_of_nonneg (div_nonneg (Tm hS).1.le hk.le)]
    exact (div_lt_iff₀ hk).2 (H _ hS hz)
  intro z hz
  have H:=im_le hh hfd h1 h0 hz
  dsimp[f] at H
  rwa [Complex.div_ofReal_im] at H

theorem actual_outer_half_funnel_radius {G:Set ℂ}{r:ℝ}(hr:0<r)(hr1:r<1)
    (hGr:G⊆closedBall (0:ℂ) r)
    {P:ℂ→ℂ}{h:ℝ}(A:AF (ball (0:ℂ) 1\G) (outerF (ball (0:ℂ) 1)) P h)
    (hOnto:∀t>0,∃ O∈outerF (ball (0:ℂ) 1),O∩(ball (0:ℂ) 1\G)⊆P '' S (min t h)):
    let m:ℝ:=-Real.log r/(2*π)
    let ρ:=Real.exp (-(2*π*(m/2)))
    ρ<1∧∀w∈ball (0:ℂ) 1,ρ<‖w‖→w∈P '' S (h/2):=by
  intro m ρ
  let E:ℂ→ℂ:=fun z=>exp (2*(π:ℂ)*I*z)
  have hm:0<m:=div_pos (neg_pos.2 (Real.log_neg hr hr1)) (by positivity)
  have hρ0:0<ρ:=Real.exp_pos _
  have hρ1:ρ<1:=Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos Real.two_pi_pos (half_pos hm)))
  have hEd:DifferentiableOn ℂ E (S m):=by dsimp[E];fun_prop
  have hNorm:∀z:ℂ,‖E z‖=Real.exp (-(2*π*z.im)):=by
    intro z
    dsimp[E]
    rw [norm_exp]
    congr 1
    simp [mul_re,mul_im] <;> ring
  have hRad:∀z∈S m,r<‖E z‖∧‖E z‖<1:=by
    intro z hz
    rw [hNorm]
    refine ⟨?_,Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos Real.two_pi_pos hz.1))⟩
    rw [←Real.exp_log hr]
    apply Real.exp_lt_exp.mpr
    have He:2*π*m= -Real.log r:=by dsimp[m];field_simp
    linarith [mul_lt_mul_of_pos_left hz.2 Real.two_pi_pos]
  have hEm:MapsTo E (S m) (ball (0:ℂ) 1\G):=fun z hz=>
    ⟨mem_ball_zero_iff.2 (hRad z hz).2,fun H=>not_le_of_gt (hRad z hz).1 (mem_closedBall_zero_iff.1 (hGr H))⟩
  have hEp:∀z∈S m,E (z+1)=E z:=by
    intro z hz
    dsimp[E]
    rw [mul_add,exp_add,mul_one,Complex.exp_two_pi_mul_I,mul_one]
  have hEnd:∀O∈outerF (ball (0:ℂ) 1),∃δ>0,∀z∈S m,z.im<δ→E z∈O:=by
    rintro O ⟨C,hCD,hCc,hCO⟩
    by_cases hCn:C.Nonempty
    · obtain ⟨a,ha,hMax⟩:=hCc.exists_isMaxOn hCn continuous_norm.continuousOn
      let t:ℝ:=(1+‖a‖)/2
      have ht:0<t:=by dsimp[t];positivity
      have ht1:t<1:=by dsimp[t];linarith [mem_ball_zero_iff.1 (hCD ha)]
      let δ:ℝ:=-Real.log t/(2*π)
      have hδ:0<δ:=div_pos (neg_pos.2 (Real.log_neg ht ht1)) (by positivity)
      refine ⟨δ,hδ,fun z hz hzi=>hCO ?_⟩
      intro H
      have h1:‖E z‖≤‖a‖:=hMax H
      have h2:t<‖E z‖:=by
        rw [hNorm,←Real.exp_log ht]
        apply Real.exp_lt_exp.2
        have hEq:2*π*δ= -Real.log t:=by dsimp[δ];field_simp
        linarith [mul_lt_mul_of_pos_left hzi Real.two_pi_pos]
      dsimp[t] at h2
      linarith [mem_ball_zero_iff.1 (hCD ha)]
    · exact ⟨1,one_pos,fun z hz hzi=>hCO (fun H=>hCn ⟨_,H⟩)⟩
  obtain ⟨T,n,Td,Tm,Te,Tp,hLow⟩:=actual_periodic_low_strip_lift hm A hOnto hEd hEm hEp hEnd
  have hRatio:=actual_strip_low_ratio hm A.h_pos Td Tm hLow
  refine ⟨hρ1,?_⟩
  intro w hw hwρ
  have hwN:0<‖w‖:=hρ0.trans hwρ
  have hw0:w≠0:=norm_pos_iff.1 hwN
  have hw1:‖w‖<1:=mem_ball_zero_iff.1 hw
  let z:ℂ:=-I*(Complex.log w/(2*(π:ℂ)))
  have hzim:z.im= -Real.log ‖w‖/(2*π):=by
    dsimp[z]
    rw [mul_im,neg_re,neg_im,I_re,I_im,show (2:ℂ)*π=((2*π:ℝ):ℂ) by push_cast; rfl,Complex.div_ofReal_re]
    simp [Complex.log_re] <;> ring
  have hz0:0<z.im:=by rw [hzim];exact div_pos (neg_pos.2 (Real.log_neg hwN hw1)) Real.two_pi_pos
  have hzm:z.im<m/2:=by
    rw [hzim]
    apply (div_lt_iff₀ Real.two_pi_pos).2
    have HH:-(2*π*(m/2))<Real.log ‖w‖:=by
      rw [←Real.exp_lt_exp,Real.exp_log hwN]
      exact hwρ
    linarith
  have hz:z∈S m:=⟨hz0,hzm.trans (half_lt_self hm)⟩
  have hEz:E z=w:=by
    dsimp[E,z]
    rw [show 2*(π:ℂ)*I*(-I*(Complex.log w/(2*(π:ℂ))))=Complex.log w by
      field_simp [Complex.ofReal_ne_zero.2 Real.pi_ne_zero]
      linear_combination -(Complex.log w)*I_sq,Complex.exp_log hw0]
  have hTlow:(T z).im<h/2:=by
    have H:=hRatio z hz
    have he:z.im/m<1/2:=(div_lt_iff₀ hm).2 (by linarith)
    exact (div_lt_iff₀ A.h_pos).1 (H.trans_lt he) |>.trans_eq (by ring)
  exact ⟨T z,⟨(Tm hz).1,hTlow⟩,(Te z hz).trans hEz⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
