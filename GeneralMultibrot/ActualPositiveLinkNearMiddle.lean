/- A degree-one link between actual nested strips pulls any selected
middle point back within uniform hyperbolic distance. -/
module
public import GeneralMultibrot.ActualEmbeddedRoundsStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
open GeneralMultibrot GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000
theorem actual_positive_link_near_middle {m₀ H₀ mR:ℝ}
    (hm₀:0<m₀)(hH₀:0<H₀)(hmR:0<mR):
    ∃B:ℝ,0<B∧∀{P Q:ℂ→ℂ}{h k:ℝ}(hmh:m₀≤h)(hhH:h≤H₀)(hMk:mR≤k)
      (L:ActualLiftedEnd P Q h){Λ:ℂ→ℂ}
      (hΛd:DifferentiableOn ℂ Λ (S k))(hΛm:MapsTo Λ (S k) (S h))
      (hΛp:∀z∈S k,Λ (z+1)=Λ z+1)
      {w:ℂ}(hw:w∈S h)(hwIm:w.im=h/2),
      ∃z∈S k,z.im=k/2∧dd (L.T' w) (L.T' (Λ z))<B:=by
  let M:=π/mR
  have hM:0≤M:=by dsimp[M];positivity
  obtain ⟨D,hD,hNear⟩:=actual_lifted_deck_near_axis hH₀ hM
  refine ⟨D+π/m₀+1,by positivity,?_⟩
  intro P Q h k hmh hhH hMk L Λ hΛd hΛm hΛp w hw hwIm
  have hh:=hm₀.trans_le hmh
  have hk:=hmR.trans_le hMk
  let z₀:ℂ:=(k/2:ℝ)*I
  have hz₀:z₀∈S k:=by simp[z₀,S,hk]
  have hz₀Im:z₀.im=k/2:=by simp[z₀,mul_im]
  have hz₁:z₀+1∈S k:=by simpa only[Int.cast_one] using add_mem hz₀ (1:ℤ)
  have hz₁Im:(z₀+1).im=k/2:=by simpa using hz₀Im
  let g:=L.T'∘Λ∘ds k
  have hgd:DifferentiableOn ℂ g (ball 0 1):=
    L.diff'.comp (hΛd.comp (ds_diff k) (fun u hu=>ds_mem hk hu)) (fun u hu=>hΛm (ds_mem hk hu))
  have hgm:MapsTo g (ball 0 1) (ball 0 1):=fun u hu=>L.maps' (hΛm (ds_mem hk hu))
  have hDD:=dd_map hgd hgm (mem_ball_zero_iff.1 (cs_mem hk hz₀)) (mem_ball_zero_iff.1 (cs_mem hk hz₁))
  change dd (L.T' (Λ (ds k (cs k z₀)))) (L.T' (Λ (ds k (cs k (z₀+1)))))≤_ at hDD
  rw[ds_cs hk hz₀,ds_cs hk hz₁,hΛp _ hz₀] at hDD
  have hBdd:=actual_strip_axis_distance hmR hMk hz₀Im hz₁Im
  have hRe:z₀.re-(z₀+1).re= -1:=by simp[add_re]
  rw[hRe,abs_neg,abs_one,mul_one] at hBdd
  obtain ⟨v,hv,hvIm,hLv⟩:=hNear hh hhH L (hΛm hz₀) (hDD.trans hBdd)
  let n:ℤ:=⌊w.re-v.re⌋
  have hn:|w.re-(v+(n:ℂ)).re|≤1:=by
    have h1:=Int.floor_le (w.re-v.re)
    have h2:=Int.lt_floor_add_one (w.re-v.re)
    change |w.re-(v.re+(n:ℝ))|≤1
    rw[abs_le]
    dsimp[n]
    constructor <;> linarith
  have hTrans:∀n:ℤ,∀z∈S k,Λ (z+n)=Λ z+n:=by
    intro n z hz
    have H:=actual_peripheral_lift_int_shift (T:=Λ) (e:=(1:ℤ))
      (fun z hz=>by simpa using hΛp z hz) z hz n
    simpa using H
  let z:=z₀+(n:ℂ)
  have hz:z∈S k:=by simpa[z] using add_mem hz₀ n
  have hzIm:z.im=k/2:=by simp[z,add_im,hz₀Im]
  have hvn:v+(n:ℂ)∈S h:=add_mem hv n
  have hvnIm:(v+(n:ℂ)).im=h/2:=by simpa using hvIm
  have hSame:Λ z=Λ z₀+n:=hTrans n _ hz₀
  have H₁:dd (L.T' (Λ z)) (L.T' (v+n))≤D:=by
    rw[hSame,actual_lifted_strip_translate_isometry hh L (hΛm hz₀) hv n]
    exact hLv
  have H₂:dd (L.T' w) (L.T' (v+n))≤π/m₀:=by
    have H:=actual_strip_axis_distance hm₀ hmh hwIm hvnIm
    have hEq:(dd (L.T' w) (L.T' (v+n)))=dd (cs h w) (cs h (v+n)):=by
      rw[actual_lifted_strip_exact_dd hh L hw hvn,actual_strip_cs_dd hh hw hvn]
    rw[hEq]
    exact H.trans (div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hn Real.pi_pos.le) hm₀.le)
  have hD:=dd_tri (mem_ball_zero_iff.1 (L.maps' hw)) (mem_ball_zero_iff.1 (L.maps' hvn))
    (mem_ball_zero_iff.1 (L.maps' (hΛm hz)))
  rw[dd_comm (L.T' (v+n)) (L.T' (Λ z))] at hD
  exact ⟨z,hz,hzIm,by linarith⟩

theorem actual_positive_link_pull_near_anchor {m₀ H₀ mR C:ℝ}
    (hm₀:0<m₀)(hH₀:0<H₀)(hmR:0<mR)(hC:0≤C):
    ∃B:ℝ,0<B∧∀{h k:ℝ}(hmh:m₀≤h)(hhH:h≤H₀)(hMk:mR≤k)
        {Λ g:ℂ→ℂ}(hΛd:DifferentiableOn ℂ Λ (S k))(hΛm:MapsTo Λ (S k) (S h))
        (hΛp:∀z∈S k,Λ (z+1)=Λ z+1)
        (hgd:DifferentiableOn ℂ g (S h))(hgm:MapsTo g (S h) (ball 0 1))
        {w:ℂ}(hw:w∈S h)(hwIm:w.im=h/2)(hwC:dd 0 (g w)≤C),
        ∃z∈S k,z.im=k/2∧dd 0 (g (Λ z))<B:=by
  obtain ⟨D,hD,hNear⟩:=actual_positive_link_near_middle hm₀ hH₀ hmR
  refine ⟨C+D,by linarith,?_⟩
  intro h k hmh hhH hMk Λ g hΛd hΛm hΛp hgd hgm w hw hwIm hwC
  have hh:=hm₀.trans_le hmh
  obtain ⟨z,hz,hzIm,hzB⟩:=hNear hmh hhH hMk (canonicalStripLiftedEnd hh)
    hΛd hΛm hΛp hw hwIm
  change dd (cs h w) (cs h (Λ z))<D at hzB
  have H:=actual_holo_strip_distance hh hgd hgm hw (hΛm hz)
  have T:=dd_tri (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (hgm hw))
    (mem_ball_zero_iff.1 (hgm (hΛm hz)))
  exact ⟨z,hz,hzIm,by linarith⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
