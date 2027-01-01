/- Exact analytic two-sided marked-round recurrence with bounded
base displacement, instead of a zero-fixed premise. This is the
nonbreaking d-way critical-monodromy variant. The displacement
is supplied by the actual deck-bound theorem. -/
module
public import GeneralMultibrot.ActualPhysicalRoundCycleFromTurn
public import GeneralMultibrot.ActualBasedDeckTurnBound
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4400000

theorem actual_uniform_embedded_rounds_step_bounded_move {D:ℕ}{m H C₁ Cmove:ℝ}(hm:0<m)(hH:0<H)(hC₁:0≤C₁)(hMove:0≤Cmove):
    ∃Cround:ℝ,0≤Cround∧∀{e:ℕ}(he:0<e)(heD:e≤D)
      {h h':ℝ}(hmh:m≤h)(hmh':m≤h')(hH':h'≤H)
      {A B:ℂ→ℂ}(hAd:DifferentiableOn ℂ A (S h))(hAm:MapsTo A (S h) (ball 0 1))
      (hBd:DifferentiableOn ℂ B (S h))(hBm:MapsTo B (S h) (ball 0 1))
      {A' B':ℂ→ℂ}(EA:EmbeddedMarkedStrip h' H A')(EB:EmbeddedMarkedStrip h' H B')
      {G G':ℂ→ℂ}(hG:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:dd 0 (G 0)≤Cmove)
      (hG':DifferentiableOn ℂ G' (ball 0 1))(hG'm:MapsTo G' (ball 0 1) (ball 0 1))(hG'0:dd 0 (G' 0)≤Cmove)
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
  let C₂:=2*C₁+B₀+C+Cmove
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
  have hA0:dd 0 (A' (Φ x))≤C₁+Cmove:=by
    rw[hEqA _ hxS]
    have H:=dd_map hG hGm (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (hAm hxS))
    have T:=dd_tri (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (hGm (show (0:ℂ)∈ball 0 1 by simp))) (mem_ball_zero_iff.1 (hGm (hAm hxS)))
    linarith [H.trans hAx,T,hG0]
  have hB0:dd 0 (B' (Φ y))≤C₁+Cmove:=by
    rw[hEqB _ hyS]
    have H:=dd_map hG' hG'm (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (hBm hyS))
    have T:=dd_tri (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (hG'm (show (0:ℂ)∈ball 0 1 by simp))) (mem_ball_zero_iff.1 (hG'm (hBm hyS)))
    linarith [H.trans hBy,T,hG'0]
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


theorem actual_embedded_rounds_cycle_geometry_bounded_move {D bound:ℕ}{m H C Bclose Cmove:ℝ}
    (hm:0<m)(hH:0<H)(hC:0≤C)(hClose0:0≤Bclose)(hMove:0≤Cmove):
    ∃E:ℝ,0≤E∧∀{q:ℕ}(hq:0<q)(hqb:q≤bound)
      (h:ℕ→ℝ)(hLo:∀i≤q,m≤h i)(hHi:∀i≤q,h i≤H)
      (A B:ℕ→ℂ→ℂ)
      (EA:∀i≤q,EmbeddedMarkedStrip (h i) H (A i))
      (EB:∀i≤q,EmbeddedMarkedStrip (h i) H (B i))
      (x y:ℕ→ℂ)(hx:∀i≤q,(x i).im=h i/2)(hy:∀i≤q,(y i).im=h i/2)
      (hAx:∀i≤q,dd 0 (A i (x i))≤C)(hBy:∀i≤q,dd 0 (B i (y i))≤C)
      (e:ℕ→ℕ)(he:∀i<q,0<e i)(heD:∀i<q,e i≤D)(hCrit:∃i<q,2≤e i)
      (Φ G G':ℕ→ℂ→ℂ)
      (hG:∀i<q,DifferentiableOn ℂ (G i) (ball 0 1)∧MapsTo (G i) (ball 0 1) (ball 0 1)∧dd 0 (G i 0)≤Cmove)
      (hG':∀i<q,DifferentiableOn ℂ (G' i) (ball 0 1)∧MapsTo (G' i) (ball 0 1) (ball 0 1)∧dd 0 (G' i 0)≤Cmove)
      (hΦ:∀i<q,DifferentiableOn ℂ (Φ i) (S (h i))∧MapsTo (Φ i) (S (h i)) (S (h (i+1)))∧
        ∀z∈S (h i),Φ i (z+(e i:ℂ))=Φ i z+1)
      (hEqA:∀i<q,∀z∈S (h i),A (i+1) (Φ i z)=G i (A i z))
      (hEqB:∀i<q,∀z∈S (h i),B (i+1) (Φ i z)=G' i (B i z))
      (hClose:|((x q).re-(y q).re)-((x 0).re-(y 0).re)|≤Bclose),
      ∀i≤q,∃z∈S (h i),z.im=h i/2∧dd 0 (A i z)≤E∧dd 0 (B i z)≤E:=by
  obtain ⟨Cround,hCr,hStep⟩:=actual_uniform_embedded_rounds_step_bounded_move (D:=D) hm hH hC hMove
  let R:=3*((bound:ℝ)*Cround+Bclose)
  have hR:0≤R:=by dsimp[R];positivity
  refine ⟨C+π*R/m,by positivity,?_⟩
  intro q hq hqb h hLo hHi A B EA EB x y hx hy hAx hBy e he heD hCrit Φ G G' hG hG' hΦ hEqA hEqB hClose i hi
  let u:=fun i=>(x i).re-(y i).re
  have hS:∀i<q,|u (i+1)-u i/(e i:ℝ)|≤Cround:=by
    intro j hj
    have hj₀:=hj.le
    have hj₁: j+1≤q:=hj
    obtain ⟨hAd,hAm⟩:=actual_embedded_marked_strip_holo (EA j hj₀)
    obtain ⟨hBd,hBm⟩:=actual_embedded_marked_strip_holo (EB j hj₀)
    obtain ⟨hGd,hGm,hG0⟩:=hG j hj
    obtain ⟨hG'd,hG'm,hG'0⟩:=hG' j hj
    obtain ⟨hΦd,hΦm,hΦp⟩:=hΦ j hj
    exact hStep (he j hj) (heD j hj) (hLo j hj₀) (hLo (j+1) hj₁) (hHi (j+1) hj₁)
      hAd hAm hBd hBm (EA (j+1) hj₁) (EB (j+1) hj₁) hGd hGm hG0 hG'd hG'm hG'0
      hΦd hΦm hΦp (hEqA j hj) (hEqB j hj) (hx j hj₀) (hy j hj₀) (hx (j+1) hj₁)
      (hy (j+1) hj₁) (hAx j hj₀) (hBy j hj₀) (hAx (j+1) hj₁) (hBy (j+1) hj₁)
  have hBound:=actual_marked_rounds_chain_bound hq hCr hClose0 u e
    (fun j hj=>he j hj) hCrit hS hClose i hi
  have hUR:|u i|≤R:=hBound.trans (by dsimp[R];gcongr)
  obtain ⟨hAd,hAm⟩:=actual_embedded_marked_strip_holo (EA i hi)
  obtain ⟨hBd,hBm⟩:=actual_embedded_marked_strip_holo (EB i hi)
  obtain ⟨z,hz,hzi,hza,hzb⟩:=actual_marked_common_middle hm (hLo i hi) hAd hAm hBd hBm
    (hx i hi) (hy i hi) (hAx i hi) (hBy i hi) hUR
  exact ⟨z,hz,hzi,hza.trans (le_add_of_nonneg_right (by positivity :0≤π*R/m)),hzb⟩


theorem actual_physical_round_cycle_from_turn_bounded_move {d bound:ℕ}{m H C M b Cmove:ℝ}
    (hm:0<m)(hH:0<H)(hC:0≤C)(hM0:0≤M)(hb:0≤b)(hMove:0≤Cmove):
    ∃E:ℝ,0≤E∧∀{q:ℕ}(hq:0<q)(hqb:q≤bound)
      (h:ℕ→ℝ)(hLo:∀i≤q,m≤h i)(hHi:∀i≤q,h i≤H)(hCyc:h q=h 0)
      (A B:ℕ→ℂ→ℂ)
      (EA:∀i≤q,EmbeddedMarkedStrip (h i) H (A i))
      (EB:∀i≤q,EmbeddedMarkedStrip (h i) H (B i))
      (x y:ℕ→ℂ)(hx:∀i≤q,(x i).im=h i/2)(hy:∀i≤q,(y i).im=h i/2)
      (hAx:∀i≤q,dd 0 (A i (x i))≤C)(hBy:∀i≤q,dd 0 (B i (y i))≤C)
      (e:ℕ→ℕ)(he:∀i<q,0<e i)(hed:∀i<q,e i≤d)(hCrit:∃i<q,2≤e i)
      (Φ G G':ℕ→ℂ→ℂ)
      (hG:∀i<q,DifferentiableOn ℂ (G i) (ball 0 1)∧MapsTo (G i) (ball 0 1) (ball 0 1)∧dd 0 (G i 0)≤Cmove)
      (hG':∀i<q,DifferentiableOn ℂ (G' i) (ball 0 1)∧MapsTo (G' i) (ball 0 1) (ball 0 1)∧dd 0 (G' i 0)≤Cmove)
      (hΦ:∀i<q,DifferentiableOn ℂ (Φ i) (S (h i))∧MapsTo (Φ i) (S (h i)) (S (h (i+1)))∧
        ∀z∈S (h i),Φ i (z+(e i:ℂ))=Φ i z+1)
      (hEqA:∀i<q,∀z∈S (h i),A (i+1) (Φ i z)=G i (A i z))
      (F R:ℂ→ℂ)(Rchild:ℕ→ℂ→ℂ)(hFd:Differentiable ℂ F)
      (hRchild:∀i≤q,DifferentiableOn ℂ (Rchild i) (ball 0 1)∧
        ∀u∈ball (0:ℂ) 1,deriv (Rchild i) u≠0)
      (hParent:∀i<q,∀u∈ball (0:ℂ) 1,F (R (G i u))=R u)
      (hCross:∀i<q,∀u∈ball (0:ℂ) 1,F (Rchild (i+1) (G' i u))=Rchild i u)
      (hRel:∀i≤q,∀z∈S (h i),R (A i z)=Rchild i (B i z))
      (hPin:∀i<q,∃w∈S (h i),B (i+1) (Φ i w)=G' i (B i w))
      (n:ℤ)(hAclose:∀z∈S (h 0),A q z=A 0 (z+n))
      (N:ℂ→ℂ)(hN:DifferentiableOn ℂ N (ball 0 1))
      (hM:∀u,‖u‖<1→dd 0 u≤C+π/m→‖N u-N 0‖≤M)
      (hEq:∀z∈S (h 0),exp (N (B q z))=exp (N (B 0 (z+n))))
      {c:ℂ}(hc:‖c‖=2*π)
      (hStep:∀z∈S (h 0),N (B 0 (z+1))=N (B 0 z)+c)
      (hSeed:∃z∈S (h 0),‖N (B q z)-N (B 0 (z+n))‖≤2*π*b),
      ∀i≤q,∃z∈S (h i),z.im=h i/2∧dd 0 (A i z)≤E∧dd 0 (B i z)≤E:=by
  obtain ⟨Bclose,hBc,hBound⟩:=actual_embedded_rounds_closing_bound hm hH hC hM0 hb
  obtain ⟨E,hE,hRounds⟩:=actual_embedded_rounds_cycle_geometry_bounded_move (D:=d) (bound:=bound) hm hH hC hBc hMove
  refine ⟨E,hE,?_⟩
  intro q hq hqb h hLo hHi hCyc A B EA EB x y hx hy hAx hBy e he hed hCrit Φ G G' hG hG' hΦ hEqA
    F R Rchild hFd hRchild hParent hCross hRel hPin n hAclose N hN hM hEq c hc hStep hSeed
  have hEqB:∀i<q,∀z∈S (h i),B (i+1) (Φ i z)=G' i (B i z):=by
    intro i hi
    have hi₀:=hi.le
    have hi₁:i+1≤q:=hi
    obtain ⟨hAd,hAm⟩:=actual_embedded_marked_strip_holo (EA i hi₀)
    obtain ⟨hBd,hBm⟩:=actual_embedded_marked_strip_holo (EB i hi₀)
    obtain ⟨hB'd,hB'm⟩:=actual_embedded_marked_strip_holo (EB (i+1) hi₁)
    obtain ⟨wd,wm,_⟩:=hΦ i hi
    obtain ⟨hG'd,hG'm,_⟩:=hG' i hi
    obtain ⟨w,hw,hW⟩:=hPin i hi
    exact actual_two_side_rounds_step hAm hBd hBm hB'd hB'm wd wm hG'd hG'm hFd
      (hRchild (i+1) hi₁).1 (hRchild i hi₀).1 (hRchild i hi₀).2
      (hParent i hi) (hCross i hi) (hRel i hi₀) (hRel (i+1) hi₁) (hEqA i hi) hw hW
  obtain ⟨hB₀d,hB₀m⟩:=actual_embedded_marked_strip_holo (EB 0 (Nat.zero_le q))
  obtain ⟨hBqd,hBqm⟩:=actual_embedded_marked_strip_holo (EB q le_rfl)
  rw[hCyc] at hBqd hBqm
  have hxq:(x q).im=h 0/2:=by rw[←hCyc]; exact hx q le_rfl
  have hyq:(y q).im=h 0/2:=by rw[←hCyc]; exact hy q le_rfl
  have hClose:=hBound (hLo 0 (Nat.zero_le q)) (EA 0 (Nat.zero_le q)) hB₀d hB₀m hBqd hBqm n
    hAclose hN hM hEq hc hStep hSeed (hx 0 (Nat.zero_le q)) (hy 0 (Nat.zero_le q)) hxq hyq
    (hAx 0 (Nat.zero_le q)) (hBy 0 (Nat.zero_le q)) (hAx q le_rfl) (hBy q le_rfl)
  exact hRounds hq hqb h hLo hHi A B EA EB x y hx hy hAx hBy e he hed hCrit Φ G G' hG hG' hΦ hEqA hEqB hClose


end GeneralMultibrot.ActualNormalizedFilledEnd
