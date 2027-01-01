/- The general d-ary round step for two actual marked strip
immersions, not only surjective strip charts. This is the exact
analytic form needed when a child access is pulled through the
genuine parent-to-child nested annular link. -/
module
public import GeneralMultibrot.ActualEmbeddedStripDisplacement
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

structure EmbeddedMarkedStrip (h H:ℝ)(g:ℂ→ℂ) where
  k:ℝ
  hk:0<k
  hkH:k≤H
  P:ℂ→ℂ
  Q:ℂ→ℂ
  E:ActualLiftedEnd P Q k
  Λ:ℂ→ℂ
  diff:DifferentiableOn ℂ Λ (S h)
  maps:MapsTo Λ (S h) (S k)
  period:∀z∈S h,Λ (z+1)=Λ z+1
  eq:∀z∈S h,g z=E.T' (Λ z)

theorem actual_embedded_marked_strip_holo {h H:ℝ}{g:ℂ→ℂ}(E:EmbeddedMarkedStrip h H g):
    DifferentiableOn ℂ g (S h)∧MapsTo g (S h) (ball 0 1):=by
  refine ⟨(E.E.diff'.comp E.diff E.maps).congr E.eq,?_⟩
  intro z hz
  rw[E.eq _ hz];exact E.E.maps' (E.maps hz)

def canonicalStripLiftedEnd {h:ℝ}(hh:0<h):ActualLiftedEnd id (cs h) h:=
  ⟨ds h,cs h,ds_diff h,fun _ hz=>ds_mem hh hz,cs_diff hh,fun _ hz=>cs_mem hh hz,
    fun _ hz=>cs_ds hh hz,fun _ hz=>ds_cs hh hz,fun _ hz=>cs_ds hh hz⟩

theorem actual_holo_strip_distance {h:ℝ}(hh:0<h){g:ℂ→ℂ}
    (hg:DifferentiableOn ℂ g (S h))(hgm:MapsTo g (S h) (ball 0 1))
    {z w:ℂ}(hz:z∈S h)(hw:w∈S h):dd (g z) (g w)≤dd (cs h z) (cs h w):=by
  have H:=dd_map (hg.comp (ds_diff h) (fun _ hu=>ds_mem hh hu))
    (hgm.comp (fun _ hu=>ds_mem hh hu)) (mem_ball_zero_iff.1 (cs_mem hh hz))
    (mem_ball_zero_iff.1 (cs_mem hh hw))
  change dd (g (ds h (cs h z))) (g (ds h (cs h w)))≤_ at H
  rwa[ds_cs hh hz,ds_cs hh hw] at H

theorem actual_uniform_embedded_rounds_step {D:ℕ}{m H C₁:ℝ}(hm:0<m)(hH:0<H)(hC₁:0≤C₁):
    ∃Cround:ℝ,0≤Cround∧∀{e:ℕ}(he:0<e)(heD:e≤D)
      {h h':ℝ}(hmh:m≤h)(hmh':m≤h')(hH':h'≤H)
      {A B:ℂ→ℂ}(hAd:DifferentiableOn ℂ A (S h))(hAm:MapsTo A (S h) (ball 0 1))
      (hBd:DifferentiableOn ℂ B (S h))(hBm:MapsTo B (S h) (ball 0 1))
      {A' B':ℂ→ℂ}(EA:EmbeddedMarkedStrip h' H A')(EB:EmbeddedMarkedStrip h' H B')
      {G G':ℂ→ℂ}(hG:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
      (hG':DifferentiableOn ℂ G' (ball 0 1))(hG'm:MapsTo G' (ball 0 1) (ball 0 1))(hG'0:G' 0=0)
      {Φ:ℂ→ℂ}(hΦd:DifferentiableOn ℂ Φ (S h))(hΦm:MapsTo Φ (S h) (S h'))
      (hΦp:∀z∈S h,Φ (z+(e:ℂ))=Φ z+1)
      (hEqA:∀z∈S h,A' (Φ z)=G (A z))(hEqB:∀z∈S h,B' (Φ z)=G' (B z))
      {x y x' y':ℂ}(hx:x.im=h/2)(hy:y.im=h/2)(hx':x'.im=h'/2)(hy':y'.im=h'/2)
      (hAx:dd 0 (A x)≤C₁)(hBy:dd 0 (B y)≤C₁)
      (hAx':dd 0 (A' x')≤C₁)(hBy':dd 0 (B' y')≤C₁),
      |(x'.re-y'.re)-(x.re-y.re)/(e:ℝ)|≤Cround:=by
  let C:=π*(D:ℝ)/m
  have hC:0≤C:=by dsimp[C];positivity
  obtain ⟨B₀,hB₀,hMid⟩:=actual_lifted_deck_near_axis hH hC
  let C₂:=2*C₁+B₀+C
  have hC₂:0≤C₂:=by dsimp[C₂];positivity
  obtain ⟨D₀,hD₀,hDisp⟩:=actual_embedded_strip_displacement hm hH hC₂
  refine ⟨2*D₀+1,by positivity,?_⟩
  intro e he heD h h' hmh hmh' hH' A B hAd hAm hBd hBm A' B' EA EB
    G G' hG hGm hG0 hG' hG'm hG'0 Φ hΦd hΦm hΦp hEqA hEqB x y x' y' hx hy hx' hy'
    hAx hBy hAx' hBy'
  obtain ⟨hA'd,hA'm⟩:=actual_embedded_marked_strip_holo EA
  obtain ⟨hB'd,hB'm⟩:=actual_embedded_marked_strip_holo EB
  have hh:=hm.trans_le hmh
  have hh':=hm.trans_le hmh'
  let L:=canonicalStripLiftedEnd hh'
  have heR:0<(e:ℝ):=by exact_mod_cast he
  have hxS:x∈S h:=⟨by rw[hx];positivity,by rw[hx];linarith⟩
  have hyS:y∈S h:=⟨by rw[hy];positivity,by rw[hy];linarith⟩
  have hx'S:x'∈S h':=⟨by rw[hx'];positivity,by rw[hx'];linarith⟩
  have hy'S:y'∈S h':=⟨by rw[hy'];positivity,by rw[hy'];linarith⟩
  have hye:y+(e:ℂ)∈S h:=by simpa only[Int.cast_natCast] using add_mem hyS (e:ℤ)
  have hyeIm:(y+(e:ℂ)).im=h/2:=by simpa using hy
  have heBound:π*(e:ℝ)/m≤C:=by dsimp[C];gcongr
  have hDD:=actual_lifted_strip_map_distance hh hh' L hΦd hΦm hyS hye
  have hSD:=actual_strip_axis_distance hm hmh hy hyeIm
  have hRe:y.re-(y+(e:ℂ)).re= -(e:ℝ):=by simp[add_re]
  rw[hRe,abs_neg,abs_of_pos heR] at hSD
  rw[hΦp _ hyS] at hDD
  obtain ⟨w,hw,hwIm,hByw⟩:=hMid hh' hH' L (hΦm hyS) ((hDD.trans hSD).trans heBound)
  let n:ℤ:=⌊(x.re-y.re)/(e:ℝ)⌋
  let s:ℂ:=x-(e*n:ℤ)
  have hsS:s∈S h:=by simpa[s,sub_eq_add_neg] using add_mem hxS (-(e*n):ℤ)
  have hsIm:s.im=h/2:=by simp[s,sub_im,hx]
  have hNr:n≤(x.re-y.re)/(e:ℝ):=Int.floor_le _
  have hNhi:(x.re-y.re)/(e:ℝ)<n+1:=Int.lt_floor_add_one _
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
  have hAsy:=actual_lifted_strip_map_distance hh hh' L hΦd hΦm hsS hyS
  have hAsw:dd (L.T' (Φ s)) (L.T' w)≤C+B₀:=by
    have H:=dd_tri (mem_ball_zero_iff.1 (L.maps' (hΦm hsS)))
      (mem_ball_zero_iff.1 (L.maps' (hΦm hyS))) (mem_ball_zero_iff.1 (L.maps' hw))
    linarith [hAsy.trans hSdist',hByw]
  have hsEq:x=s+(e*n:ℤ):=by dsimp[s];ring
  have hΦx:Φ x=Φ s+(n:ℂ):=by nth_rw 1[hsEq];exact actual_divided_rounds_integer_shift hΦp n s hsS
  have hWn:w+n∈S h':=add_mem hw n
  have hWnIm:(w+n).im=h'/2:=by simpa using hwIm
  have hGs:dd (L.T' (Φ x)) (L.T' (w+n))≤C+B₀:=by
    rw[hΦx,actual_lifted_strip_translate_isometry hh' L (hΦm hsS) hw n]
    exact hAsw
  have hAxw:dd (A' (Φ x)) (A' (w+n))≤C+B₀:=
    (actual_holo_strip_distance hh' hA'd hA'm (hΦm hxS) hWn).trans hGs
  have hByw':dd (B' (Φ y)) (B' w)≤B₀:=
    (actual_holo_strip_distance hh' hB'd hB'm (hΦm hyS) hw).trans hByw
  have hA0:dd 0 (A' (Φ x))≤C₁:=by
    rw[hEqA _ hxS]
    have H:=dd_map hG hGm (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (hAm hxS))
    rw[hG0] at H;exact H.trans hAx
  have hB0:dd 0 (B' (Φ y))≤C₁:=by
    rw[hEqB _ hyS]
    have H:=dd_map hG' hG'm (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (hBm hyS))
    rw[hG'0] at H;exact H.trans hBy
  have hAtri:dd (A' x') (A' (w+n))≤C₂:=by
    have H₁:=dd_tri (mem_ball_zero_iff.1 (hA'm hx'S)) (show ‖(0:ℂ)‖<1 by simp)
      (mem_ball_zero_iff.1 (hA'm (hΦm hxS)))
    have H₂:=dd_tri (mem_ball_zero_iff.1 (hA'm hx'S)) (mem_ball_zero_iff.1 (hA'm (hΦm hxS)))
      (mem_ball_zero_iff.1 (hA'm hWn))
    rw[dd_comm (A' x') 0] at H₁
    dsimp[C₂];linarith
  have hBtri:dd (B' y') (B' w)≤C₂:=by
    have H₁:=dd_tri (mem_ball_zero_iff.1 (hB'm hy'S)) (show ‖(0:ℂ)‖<1 by simp)
      (mem_ball_zero_iff.1 (hB'm (hΦm hyS)))
    have H₂:=dd_tri (mem_ball_zero_iff.1 (hB'm hy'S)) (mem_ball_zero_iff.1 (hB'm (hΦm hyS)))
      (mem_ball_zero_iff.1 (hB'm hw))
    rw[dd_comm (B' y') 0] at H₁
    dsimp[C₂];linarith
  rw[EA.eq _ hx'S,EA.eq _ hWn] at hAtri
  rw[EB.eq _ hy'S,EB.eq _ hw] at hBtri
  have hFA:=hDisp hmh' EA.hk EA.hkH EA.E EA.diff EA.maps EA.period hx' hWnIm hAtri
  have hFB:=hDisp hmh' EB.hk EB.hkH EB.E EB.diff EB.maps EB.period hy' hwIm hBtri
  rw[add_re,intCast_re] at hFA
  rw[abs_le] at hFA hFB hnNear ⊢
  constructor <;> linarith

end GeneralMultibrot.ActualNormalizedFilledEnd
