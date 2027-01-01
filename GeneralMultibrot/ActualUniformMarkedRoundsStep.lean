/- One actual marked return divides the relative horizontal turn
by its genuine degree. General degree version of the two-sided
round estimate: all constants depend only on the given uniform
heights, degree bound and near-anchor bound. -/
module
public import GeneralMultibrot.ActualStripExactAxisDistance
public import GeneralMultibrot.ActualOuterAxisRingTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3800000

theorem actual_divided_rounds_integer_shift {e:ℕ}{h:ℝ}{Φ:ℂ→ℂ}
    (hΦ:∀z∈S h,Φ (z+(e:ℂ))=Φ z+1):
    ∀n:ℤ,∀z∈S h,Φ (z+(e*n:ℤ))=Φ z+n:=by
  intro n
  induction n using Int.induction_on with
  | zero=>intro z hz;simp
  | succ n ih=>
    intro z hz
    have H:=hΦ _ (add_mem hz (e*n:ℤ))
    push_cast at H ⊢
    rw[show z+(e:ℂ)*((n:ℂ)+1)=z+(e:ℂ)*n+e by ring,H]
    simpa only[Int.cast_mul,Int.cast_natCast,add_assoc] using congrArg (fun x:ℂ=>x+1) (ih z hz)
  | pred n ih=>
    intro z hz
    have H:=hΦ _ (add_mem hz (e*(-n-1):ℤ))
    push_cast at H ih ⊢
    rw[show z+(e:ℂ)*(-(n:ℂ)-1)+e=z+(e:ℂ)*(-(n:ℂ)) by ring,ih z hz] at H
    linear_combination -H

theorem actual_lifted_strip_map_distance {h k:ℝ}(hh:0<h)(hk:0<k)
    {P Q Φ:ℂ→ℂ}(L:ActualLiftedEnd P Q k)
    (hΦd:DifferentiableOn ℂ Φ (S h))(hΦm:MapsTo Φ (S h) (S k))
    {z w:ℂ}(hz:z∈S h)(hw:w∈S h):
    dd (L.T' (Φ z)) (L.T' (Φ w))≤dd (cs h z) (cs h w):=by
  let g:=L.T'∘Φ∘ds h
  have hgd:DifferentiableOn ℂ g (ball 0 1):=
    L.diff'.comp (hΦd.comp (ds_diff h) (fun u hu=>ds_mem hh hu)) (fun u hu=>hΦm (ds_mem hh hu))
  have hgm:MapsTo g (ball 0 1) (ball 0 1):=fun u hu=>L.maps' (hΦm (ds_mem hh hu))
  have H:=dd_map hgd hgm (mem_ball_zero_iff.1 (cs_mem hh hz)) (mem_ball_zero_iff.1 (cs_mem hh hw))
  change dd (L.T' (Φ (ds h (cs h z)))) (L.T' (Φ (ds h (cs h w))))≤_ at H
  rwa[ds_cs hh hz,ds_cs hh hw] at H

theorem actual_uniform_marked_rounds_step {D:ℕ}{m H C₁:ℝ}(hm:0<m)(hH:0<H)(hC₁:0≤C₁):
    ∃Cround:ℝ,0≤Cround∧∀{e:ℕ}(he:0<e)(heD:e≤D)
      {h h':ℝ}(hmh:m≤h)(hmh':m≤h')(hH':h'≤H)
      {A B:ℂ→ℂ}(hAd:DifferentiableOn ℂ A (S h))(hAm:MapsTo A (S h) (ball 0 1))
      (hBd:DifferentiableOn ℂ B (S h))(hBm:MapsTo B (S h) (ball 0 1))
      {P Q P' Q':ℂ→ℂ}(A':ActualLiftedEnd P Q h')(B':ActualLiftedEnd P' Q' h')
      {G G':ℂ→ℂ}(hG:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
      (hG':DifferentiableOn ℂ G' (ball 0 1))(hG'm:MapsTo G' (ball 0 1) (ball 0 1))(hG'0:G' 0=0)
      {Φ:ℂ→ℂ}(hΦd:DifferentiableOn ℂ Φ (S h))(hΦm:MapsTo Φ (S h) (S h'))
      (hΦp:∀z∈S h,Φ (z+(e:ℂ))=Φ z+1)
      (hEqA:∀z∈S h,A'.T' (Φ z)=G (A z))(hEqB:∀z∈S h,B'.T' (Φ z)=G' (B z))
      {x y x' y':ℂ}(hx:x.im=h/2)(hy:y.im=h/2)(hx':x'.im=h'/2)(hy':y'.im=h'/2)
      (hAx:dd 0 (A x)≤C₁)(hBy:dd 0 (B y)≤C₁)
      (hAx':dd 0 (A'.T' x')≤C₁)(hBy':dd 0 (B'.T' y')≤C₁),
      |(x'.re-y'.re)-(x.re-y.re)/(e:ℝ)|≤Cround:=by
  let C:=π*(D:ℝ)/m
  have hC:0≤C:=by dsimp[C];positivity
  obtain ⟨B₀,hB₀,hMid⟩:=actual_lifted_deck_near_axis hH hC
  let C₂:=2*C₁+B₀+C
  have hC₂:0≤C₂:=by dsimp[C₂];positivity
  refine ⟨2*(H/π)*C₂+1,by positivity,?_⟩
  intro e he heD h h' hmh hmh' hH' A B hAd hAm hBd hBm P Q P' Q' A' B'
    G G' hG hGm hG0 hG' hG'm hG'0 Φ hΦd hΦm hΦp hEqA hEqB x y x' y' hx hy hx' hy'
    hAx hBy hAx' hBy'
  have hh:=hm.trans_le hmh
  have hh':=hm.trans_le hmh'
  have heR:0<(e:ℝ):=by exact_mod_cast he
  have hxS:x∈S h:=⟨by rw[hx];positivity,by rw[hx];linarith⟩
  have hyS:y∈S h:=⟨by rw[hy];positivity,by rw[hy];linarith⟩
  have hx'S:x'∈S h':=⟨by rw[hx'];positivity,by rw[hx'];linarith⟩
  have hy'S:y'∈S h':=⟨by rw[hy'];positivity,by rw[hy'];linarith⟩
  have hye:y+(e:ℂ)∈S h:=by simpa only[Int.cast_natCast] using add_mem hyS (e:ℤ)
  have hyeIm:(y+(e:ℂ)).im=h/2:=by simpa using hy
  have heBound:π*(e:ℝ)/m≤C:=by dsimp[C];gcongr
  have hDD:=actual_lifted_strip_map_distance hh hh' B' hΦd hΦm hyS hye
  have hSD:=actual_strip_axis_distance hm hmh hy hyeIm
  have hRe:y.re-(y+(e:ℂ)).re= -(e:ℝ):=by simp[add_re]
  rw[hRe,abs_neg,abs_of_pos heR] at hSD
  rw[hΦp _ hyS] at hDD
  obtain ⟨w,hw,hwIm,hByw⟩:=hMid hh' hH' B' (hΦm hyS) ((hDD.trans hSD).trans heBound)
  let n:ℤ:=⌊(x.re-y.re)/(e:ℝ)⌋
  let s:ℂ:=x-(e*n:ℤ)
  have hsS:s∈S h:=by simpa[s,sub_eq_add_neg] using add_mem hxS (-(e*n):ℤ)
  have hsIm:s.im=h/2:=by simp[s,sub_im,hx]
  have hFlo:=Int.floor_le ((x.re-y.re)/(e:ℝ))
  have hFlo':=(Int.lt_floor_add_one ((x.re-y.re)/(e:ℝ)))
  have hNr:n≤(x.re-y.re)/(e:ℝ):=hFlo
  have hNhi:(x.re-y.re)/(e:ℝ)<n+1:=hFlo'
  have hsRe:s.re=x.re-(e:ℝ)*n:=by simp[s,sub_re,Int.cast_mul]
  have hsNear:|s.re-y.re|≤e:=by
    have H₁: (n:ℝ)*e≤x.re-y.re:=(le_div_iff₀ heR).1 hNr
    have H₂: x.re-y.re<((n:ℝ)+1)*e:=(div_lt_iff₀ heR).1 hNhi
    rw[hsRe,abs_le]
    constructor <;> nlinarith
  have hnNear:|(n:ℝ)-(x.re-y.re)/(e:ℝ)|≤1:=by rw[abs_le];constructor <;> linarith
  have hSdist:=actual_strip_axis_distance hm hmh hsIm hy
  have hSdist':dd (cs h s) (cs h y)≤C:=hSdist.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsNear Real.pi_pos.le) hm.le).trans heBound)
  have hAsy:=actual_lifted_strip_map_distance hh hh' A' hΦd hΦm hsS hyS
  have hSame:dd (A'.T' (Φ y)) (A'.T' w)=dd (B'.T' (Φ y)) (B'.T' w):=by
    rw[actual_lifted_strip_exact_dd hh' A' (hΦm hyS) hw,actual_lifted_strip_exact_dd hh' B' (hΦm hyS) hw]
  have hAsw:dd (A'.T' (Φ s)) (A'.T' w)≤C+B₀:=by
    have H:=dd_tri (mem_ball_zero_iff.1 (A'.maps' (hΦm hsS)))
      (mem_ball_zero_iff.1 (A'.maps' (hΦm hyS))) (mem_ball_zero_iff.1 (A'.maps' hw))
    rw[hSame] at H
    linarith [hAsy.trans hSdist',hByw]
  have hsEq:x=s+(e*n:ℤ):=by dsimp[s];ring
  have hΦx:Φ x=Φ s+(n:ℂ):=by nth_rw 1[hsEq];exact actual_divided_rounds_integer_shift hΦp n s hsS
  have hAxw:dd (A'.T' (Φ x)) (A'.T' (w+n))≤C+B₀:=by
    rw[hΦx,actual_lifted_strip_translate_isometry hh' A' (hΦm hsS) hw n]
    exact hAsw
  have hA0:dd 0 (A'.T' (Φ x))≤C₁:=by
    rw[hEqA _ hxS]
    have H:=dd_map hG hGm (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (hAm hxS))
    rw[hG0] at H
    exact H.trans hAx
  have hB0:dd 0 (B'.T' (Φ y))≤C₁:=by
    rw[hEqB _ hyS]
    have H:=dd_map hG' hG'm (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (hBm hyS))
    rw[hG'0] at H
    exact H.trans hBy
  have hWn:w+n∈S h':=add_mem hw n
  have hWnIm:(w+n).im=h'/2:=by simpa using hwIm
  have hAtri:dd (A'.T' x') (A'.T' (w+n))≤C₂:=by
    have H₁:=dd_tri (mem_ball_zero_iff.1 (A'.maps' hx'S)) (show ‖(0:ℂ)‖<1 by simp)
      (mem_ball_zero_iff.1 (A'.maps' (hΦm hxS)))
    have H₂:=dd_tri (mem_ball_zero_iff.1 (A'.maps' hx'S)) (mem_ball_zero_iff.1 (A'.maps' (hΦm hxS)))
      (mem_ball_zero_iff.1 (A'.maps' hWn))
    rw[dd_comm (A'.T' x') 0] at H₁
    dsimp[C₂];linarith
  have hBtri:dd (B'.T' y') (B'.T' w)≤C₂:=by
    have H₁:=dd_tri (mem_ball_zero_iff.1 (B'.maps' hy'S)) (show ‖(0:ℂ)‖<1 by simp)
      (mem_ball_zero_iff.1 (B'.maps' (hΦm hyS)))
    have H₂:=dd_tri (mem_ball_zero_iff.1 (B'.maps' hy'S)) (mem_ball_zero_iff.1 (B'.maps' (hΦm hyS)))
      (mem_ball_zero_iff.1 (B'.maps' hw))
    rw[dd_comm (B'.T' y') 0] at H₁
    dsimp[C₂];linarith
  rw[actual_lifted_axis_distance_exact hh' A' hx' hWnIm] at hAtri
  rw[actual_lifted_axis_distance_exact hh' B' hy' hwIm] at hBtri
  have hFA:|x'.re-(w+n).re|≤(H/π)*C₂:=by
    have H₁:π*|x'.re-(w+n).re|≤C₂*h':=(div_le_iff₀ hh').1 hAtri
    have H₂:π*|x'.re-(w+n).re|≤C₂*H:=H₁.trans (mul_le_mul_of_nonneg_left hH' hC₂)
    have H₃:|x'.re-(w+n).re|≤(H*C₂)/π:=(le_div_iff₀ Real.pi_pos).2 (by simpa only[mul_comm] using H₂)
    convert H₃ using 1 <;> ring
  have hFB:|y'.re-w.re|≤(H/π)*C₂:=by
    have H₁:π*|y'.re-w.re|≤C₂*h':=(div_le_iff₀ hh').1 hBtri
    have H₂:π*|y'.re-w.re|≤C₂*H:=H₁.trans (mul_le_mul_of_nonneg_left hH' hC₂)
    have H₃:|y'.re-w.re|≤(H*C₂)/π:=(le_div_iff₀ Real.pi_pos).2 (by simpa only[mul_comm] using H₂)
    convert H₃ using 1 <;> ring
  rw[add_re,intCast_re] at hFA
  rw[abs_le] at hFA hFB hnNear ⊢
  constructor <;> linarith

end GeneralMultibrot.ActualNormalizedFilledEnd
