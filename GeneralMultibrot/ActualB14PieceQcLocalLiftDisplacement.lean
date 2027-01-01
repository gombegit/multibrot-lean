/-  The short-step chart estimate for PieceQc.  In the analytic
part of a physical collar, lift an actual holomorphic disk.  In
the bump part, lift one actual round target ball.  Both lifts
are identified with the original continuous based lift, not
with a separately chosen endpoint in its fiber. -/
module
public import GeneralMultibrot.ActualB14PieceQcRelativeMaps
public import GeneralMultibrot.UnboundedPunctureCharts
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPunctureCharts
namespace GeneralMultibrot.ActualB14PieceQc
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 3200000

private theorem dd_zero_le_half {w:ℂ}(hw:‖w‖≤1/2):
    dd 0 w≤dd 0 (1/2:ℂ):=by
  apply dd_le_dd (by simp) (by norm_num [norm_div])
  rw[pd_zero,pd_zero]
  simpa [norm_div] using hw

private theorem affine_disk_maps (x:ℂ){s:ℝ}(hs:0<s):
    MapsTo (fun w:ℂ=>x+(s:ℂ)*w) 𝔻 (ball x s):=by
  intro w hw
  rw[mem_ball_iff_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg hs.le]
  simpa only[mul_one] using (mul_lt_mul_iff_right₀ hs).2 (mem_ball_zero_iff.1 hw)

private theorem scaled_center_norm {x z:ℂ}{s:ℝ}(hs:0<s)(hz:dist z x≤s/2):
    ‖(z-x)/(s:ℂ)‖≤1/2:=by
  rw[norm_div,norm_real,Real.norm_of_nonneg hs.le,div_le_iff₀ hs]
  rw[dist_eq_norm] at hz
  linarith

/-- Analytic case: the same lift T has uniformly bounded
hyperbolic displacement over half a physical source disk. -/
theorem actual_piece_holomorphic_short_lift
    {O V:Set ℂ}{p q H T:ℂ→ℂ}(hp:Univ O p)(hq:Univ V q)
    (hT:ContinuousOn T 𝔻)(hTm:MapsTo T 𝔻 𝔻)
    (hH:MapsTo H O V)(hSq:∀z∈𝔻,q (T z)=H (p z))
    {x y:ℂ}{s:ℝ}(hs:0<s)(hBall:ball x s⊆𝔻)
    (hHol:DifferentiableOn ℂ (H∘p) (ball x s))(hy:dist y x≤s/2):
    dd (T x) (T y)≤dd 0 (1/2:ℂ):=by
  let e:ℂ→ℂ:=fun w=>x+(s:ℂ)*w
  have he:MapsTo e 𝔻 (ball x s):=affine_disk_maps x hs
  have hem:MapsTo e 𝔻 𝔻:=he.mono_right hBall
  have hec:Differentiable ℂ e:=(differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  have he0:e 0=x:=by simp[e]
  have hx:x∈𝔻:=hBall (mem_ball_self hs)
  let f:ℂ→ℂ:=(H∘p)∘e
  have hf:DifferentiableOn ℂ f 𝔻:=hHol.comp hec.differentiableOn he
  have hfm:MapsTo f 𝔻 V:=hH.comp (hp.maps.comp hem)
  have hPin:q (T x)=f 0:=by rw[show f 0=H (p x) from congrArg (H∘p) he0];exact hSq x hx
  obtain ⟨F,hFd,hFm,hFs,hF0⟩:=hq.lift f hf hfm 0 (by simp) (T x) (hTm hx) hPin
  have hEqual:EqOn F (T∘e) 𝔻:=by
    apply lift_eq (convex_ball (0:ℂ) 1).isPreconnected hFd.continuousOn (hT.comp hec.continuous.continuousOn hem)
      (fun z hz=>hq.inj_near (mem_ball_zero_iff.1 (hFm hz)))
    · intro z hz;rw[hFs z hz]
      exact (hSq _ (hem hz)).symm
    · exact (mem_ball_self one_pos)
    · simpa only[Function.comp_apply,he0] using hF0
  let v:ℂ:=(y-x)/(s:ℂ)
  have hvn:‖v‖≤1/2:=scaled_center_norm hs hy
  have hv: v∈𝔻:=mem_ball_zero_iff.2 (hvn.trans_lt (by norm_num))
  have hev:e v=y:=by
    dsimp[e,v]
    rw[mul_comm (s:ℂ),div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hs.ne')]
    ring
  have hDD:=dd_map hFd hFm (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 hv)
  rw[hF0,hEqual hv,Function.comp_apply,hev] at hDD
  exact hDD.trans (dd_zero_le_half hvn)

/-- Bump case: no differentiability of H is required.  The actual
target ball has an analytic section through T(x); continuous
lift uniqueness matches it to T on the whole small source disk. -/
theorem actual_piece_target_ball_short_lift
    {O V:Set ℂ}{p q H T:ℂ→ℂ}(hp:Univ O p)(hq:Univ V q)
    (hT:ContinuousOn T 𝔻)(hTm:MapsTo T 𝔻 𝔻)
    (hH:ContinuousOn H O)(hSq:∀z∈𝔻,q (T z)=H (p z))
    {x y:ℂ}{s δ:ℝ}(hs:0<s)(hδ:0<δ)(hBall:ball x s⊆𝔻)
    (hTarget:ball (H (p x)) δ⊆V)
    (hNear:∀z∈ball x s,dist (H (p z)) (H (p x))≤δ/2)
    (hy:y∈ball x s):
    dd (T x) (T y)≤dd 0 (1/2:ℂ):=by
  have hx:x∈𝔻:=hBall (mem_ball_self hs)
  let a:=H (p x)
  let f:ℂ→ℂ:=fun w=>a+(δ:ℂ)*w
  have hfd:Differentiable ℂ f:=(differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  have hfm:MapsTo f 𝔻 V:=(affine_disk_maps a hδ).mono_right hTarget
  have hf0:f 0=a:=by simp[f]
  have hPin:q (T x)=f 0:=by rw[hf0];exact hSq x hx
  obtain ⟨F,hFd,hFm,hFs,hF0⟩:=hq.lift f hfd.differentiableOn hfm 0 (by simp) (T x) (hTm hx) hPin
  let g:ℂ→ℂ:=fun z=>(H (p z)-a)/(δ:ℂ)
  have hgn(z:ℂ)(hz:z∈ball x s):‖g z‖≤1/2:=scaled_center_norm hδ (hNear z hz)
  have hgm:MapsTo g (ball x s) 𝔻:=fun z hz=>mem_ball_zero_iff.2 ((hgn z hz).trans_lt (by norm_num))
  have hgc:ContinuousOn g (ball x s):=
    ((hH.comp (hp.diff.continuousOn.mono hBall) (hp.maps.mono_left hBall)).sub continuousOn_const).div_const _
  have hg0:g x=0:=by simp[g,a]
  have hfSinv(z:ℂ):f (g z)=H (p z):=by
    dsimp[f,g]
    rw[mul_comm (δ:ℂ),div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hδ.ne')]
    ring
  have hEqual:EqOn (F∘g) T (ball x s):=by
    apply lift_eq (convex_ball x s).isPreconnected (hFd.continuousOn.comp hgc hgm) (hT.mono hBall)
      (fun z hz=>hq.inj_near (mem_ball_zero_iff.1 (hFm (hgm hz))))
    · intro z hz
      rw[Function.comp_apply,hFs _ (hgm hz),hfSinv]
      exact (hSq z (hBall hz)).symm
    · exact mem_ball_self hs
    · simpa only[Function.comp_apply,hg0] using hF0
  have hDD:=dd_map hFd hFm (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (hgm hy))
  rw[hF0,show F (g y)=T y from hEqual hy] at hDD
  exact hDD.trans (dd_zero_le_half (hgn y hy))

end GeneralMultibrot.ActualB14PieceQc
