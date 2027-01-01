/- Relative turn between two genuine access lifts, measured about
one actually omitted point. A bounded logarithm change at a seed
bounds the difference between their near-anchor middle coordinates.
No assumption that the two lifts are the same global strip sheet. -/
module
public import GeneralMultibrot.ActualMarkedLogBound
public import GeneralMultibrot.ActualStripExactAxisDistance
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
public import GeneralMultibrot.CanonicalWinding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_log_deck_integer_shift {h:ℝ}{L:ℂ→ℂ}{c:ℂ}(hc:c≠0)
    (hShift:∀z∈S h,L (z+1)=L z+c):
    ∀z∈S h,∀n:ℤ,L (z+n)=L z+(n:ℂ)*c:=by
  have H:∀z∈S h,(L (z+1))/c=L z/c+1:=fun z hz=>by rw[hShift _ hz,add_div,div_self hc]
  intro z hz n
  have h:=actual_peripheral_lift_int_shift (T:=fun z=>L z/c) (e:=1)
    (fun z hz=>by simpa using H z hz) z hz n
  simp only[Int.cast_one,mul_one] at h
  apply (div_left_inj' hc).mp
  rw[h,add_div,mul_div_cancel_right₀ _ hc]

theorem actual_marked_turn_core {m h C M b:ℝ}(hm:0<m)(hmh:m≤h)
    {N L₀ L₁:ℂ→ℂ}(hN:DifferentiableOn ℂ N (ball 0 1))
    (hM:∀u,‖u‖<1→dd 0 u≤C+π/m→‖N u-N 0‖≤M)
    (hL₀:DifferentiableOn ℂ L₀ (S h))(hL₀m:MapsTo L₀ (S h) (ball 0 1))
    (hL₁:DifferentiableOn ℂ L₁ (S h))(hL₁m:MapsTo L₁ (S h) (ball 0 1))
    (hEq:∀z∈S h,exp (N (L₁ z))=exp (N (L₀ z)))
    {c:ℂ}(hc:‖c‖=2*π)
    (hStep:∀z∈S h,N (L₀ (z+1))=N (L₀ z)+c)
    (hSeed:∃z∈S h,‖N (L₁ z)-N (L₀ z)‖≤2*π*b)
    {x y:ℂ}(hx:x.im=h/2)(hy:y.im=h/2)
    (hNx:dd 0 (L₀ x)≤C)(hNy:dd 0 (L₁ y)≤C):
    |y.re-x.re|≤M/π+b+1:=by
  have hh:=hm.trans_le hmh
  have hP:0<π/m:=div_pos Real.pi_pos hm
  have hc0:c≠0:=norm_pos_iff.1 (by rw[hc];positivity)
  obtain ⟨w,hw,hW⟩:=hSeed
  have hxS:x∈S h:=⟨by rw[hx];positivity,by rw[hx];linarith⟩
  have hyS:y∈S h:=⟨by rw[hy];positivity,by rw[hy];linarith⟩
  have hConst:N (L₁ y)-N (L₀ y)=N (L₁ w)-N (L₀ w):=by
    have H:=log_unique (convex_S _).isPreconnected
      (L₁:=fun z=>N (L₁ z)) (L₂:=fun z=>N (L₀ z))
      (hN.continuousOn.comp hL₁.continuousOn hL₁m) (hN.continuousOn.comp hL₀.continuousOn hL₀m) hEq hw hyS
    linear_combination H
  let n:ℤ:=⌊y.re-x.re⌋
  let s:ℂ:=y-(n:ℂ)
  have hs:s∈S h:=by simpa[s,sub_eq_add_neg] using add_mem hyS (-n)
  have hsIm:s.im=h/2:=by simp[s,sub_im,hy]
  have hNr:n≤y.re-x.re:=Int.floor_le _
  have hNhi:y.re-x.re<n+1:=Int.lt_floor_add_one _
  have hsRe:s.re=y.re-n:=by simp[s,sub_re]
  have hsNear:|x.re-s.re|≤1:=by rw[hsRe,abs_le];constructor <;> linarith
  have hnNear:|(n:ℝ)-(y.re-x.re)|≤1:=by rw[abs_le];constructor <;> linarith
  have hShift:=actual_log_deck_integer_shift (L:=fun z=>N (L₀ z)) hc0 hStep s hs n
  have hK:N (L₀ y)=N (L₀ s)+(n:ℂ)*c:=by
    change N (L₀ (s+n))=N (L₀ s)+(n:ℂ)*c at hShift
    simpa[s] using hShift
  let g:=fun z=>L₀ (ds h z)
  have hgd:DifferentiableOn ℂ g (ball 0 1):=hL₀.comp (ds_diff h) (fun z hz=>ds_mem hh hz)
  have hgm:MapsTo g (ball 0 1) (ball 0 1):=fun z hz=>hL₀m (ds_mem hh hz)
  have hDD:=dd_map hgd hgm (mem_ball_zero_iff.1 (cs_mem hh hxS)) (mem_ball_zero_iff.1 (cs_mem hh hs))
  change dd (L₀ (ds h (cs h x))) (L₀ (ds h (cs h s)))≤_ at hDD
  rw[ds_cs hh hxS,ds_cs hh hs] at hDD
  have hSD:=actual_strip_axis_distance hm hmh hx hsIm
  have hSD':dd (cs h x) (cs h s)≤π/m:=hSD.trans
    (div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hsNear Real.pi_pos.le) hm.le)
  have hNs:dd 0 (L₀ s)≤C+π/m:=by
    have H:=dd_tri (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (hL₀m hxS)) (mem_ball_zero_iff.1 (hL₀m hs))
    linarith[hDD.trans hSD']
  have hM₀:=hM _ (mem_ball_zero_iff.1 (hL₀m hs)) hNs
  have hM₁:=hM _ (mem_ball_zero_iff.1 (hL₁m hyS)) (by linarith)
  have hRound:‖(n:ℂ)*c‖≤2*M+2*π*b:=by
    have H:(n:ℂ)*c=(N (L₁ y)-N 0)-(N (L₀ s)-N 0)-(N (L₁ w)-N (L₀ w)):=by
      rw[←hConst,hK];ring
    rw[H]
    have h1:=norm_sub_le (N (L₁ y)-N 0-(N (L₀ s)-N 0)) (N (L₁ w)-N (L₀ w))
    have h2:=norm_sub_le (N (L₁ y)-N 0) (N (L₀ s)-N 0)
    linarith
  rw[norm_mul,hc,Complex.norm_intCast] at hRound
  have hAbs:|(n:ℝ)|≤M/π+b:=by
    have H: |(n:ℝ)|≤(2*M+2*π*b)/(2*π):=(le_div_iff₀ (by positivity:0<2*π)).2 hRound
    convert H using 1
    field_simp[Real.pi_ne_zero]
    <;> ring
  rw[abs_le] at hAbs hnNear ⊢
  constructor <;> linarith

end GeneralMultibrot.ActualNormalizedFilledEnd
