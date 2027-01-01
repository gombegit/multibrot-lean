/- Uniform upper height of the genuinely marked outer funnel.
Every horizontal physical loop surrounds two separated omitted
points, and its embedded lower half has area at most a fixed disk.
Thus the outer height is bounded in terms of true child diameter. -/
module
public import GeneralMultibrot.ActualOuterFunnelMarkedLog
public import GeneralMultibrot.ActualFunnelHeightSiblingBound
public import GeneralMultibrot.ActualPrimitiveFixedHeightCollar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal
open GeneralMultibrot GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ActualFiniteStripBandLifts
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPrimitiveFixedHeightCollar
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_outer_funnel_uniform_height {ι:Type}{Y:Set ℂ}{F:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(A:Sys Y F P h)(i:ι)
    (hY:Y⊆ball (0:ℂ) 1){a b:ℂ}{δ:ℝ}(hδ:0<δ)(hSpan:δ≤dist a b)
    (hLog:∀v∈({a,b}:Set ℂ),∃l:ℂ→ℂ,DifferentiableOn ℂ l (S (h i))∧
      (∀z∈S (h i),exp (l z)=P i z-v)∧(∀z∈S (h i),l (z+1)=l z+2*π*I)):
    h i≤8*π*(1+δ)^2/δ^2:=by
  let height:=h i/2
  have hh:=A.pos i
  have ht:0<height:=half_pos hh
  have htH:height<h i:=half_lt_self hh
  have hPBand:DifferentiableOn ℂ (P i) (extendedBand 0 height):=
    (A.af i).diff.mono (extendedBand_strip le_rfl htH.le)
  have hInject:InjOn (P i) (fundamentalBand 0 height):=by
    intro z hz w hw he
    have hzS:z∈S height:=extendedBand_strip le_rfl le_rfl (fundamentalBand_sub _ _ hz)
    have hwS:w∈S height:=extendedBand_strip le_rfl le_rfl (fundamentalBand_sub _ _ hw)
    obtain ⟨n,hn⟩:=actual_sys_half_fibers A i hzS hwS he
    have H:w.re=z.re+(n:ℝ):=by simpa using congrArg Complex.re hn
    have h1:(-1:ℤ)<n:=by exact_mod_cast (show (-1:ℝ)<(n:ℝ) by linarith[hz.1.1,hz.1.2,hw.1.1,hw.1.2])
    have h2:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith[hz.1.1,hz.1.2,hw.1.1,hw.1.2])
    have hn0:n=0:=by omega
    simpa[hn0] using hn.symm
  have hLength:∀y∈Ioo (0:ℝ) height,ENNReal.ofReal (δ/2)≤∫⁻x in Ico (0:ℝ) 1,
      (ball (0:ℂ) (1+δ)).indicator (fun _=>(1:ℝ≥0∞)) (P i ((x:ℂ)+(y:ℂ)*I))*‖deriv (P i) ((x:ℂ)+(y:ℂ)*I)‖ₑ:=by
    intro y hy
    let g:ℝ→ℂ:=fun t=>(t:ℂ)+(y:ℂ)*I
    let γ:ℝ→ℂ:=P i∘g
    let γ':ℝ→ℂ:=fun t=>deriv (P i) (g t)
    have hG:∀t:ℝ,g t∈S (h i):=fun t=>by simp[g,S,mul_im,hy.1,hy.2.trans htH]
    have hγ:ContinuousOn γ (Icc (0:ℝ) 1):=(A.af i).diff.continuousOn.comp (by fun_prop) (fun t _=>hG t)
    have hγ':ContinuousOn γ' (Icc (0:ℝ) 1):=
      (((A.af i).diff.analyticOnNhd (isOpen_S _)).deriv.continuousOn).comp (by fun_prop) (fun t _=>hG t)
    have hDerivative:∀t∈Icc (0:ℝ) 1,HasDerivAt γ (γ' t) t:=by
      intro t ht
      have H:=(((A.af i).diff.differentiableAt ((isOpen_S _).mem_nhds (hG t))).hasDerivAt).comp
        (t:ℂ) ((hasDerivAt_id (t:ℂ)).add_const ((y:ℂ)*I))
      simpa[γ,γ',g,Function.comp_def] using H.comp_ofReal
    have h01:γ 0=γ 1:=by
      change P i (g 0)=P i (g 1)
      rw[show g 1=g 0+1 by simp[g,add_comm],(A.af i).period _ (hG 0)]
    have hWind:∀v∈({a,b}:Set ℂ),wind γ v≠0:=by
      intro v hv
      obtain ⟨l,ld,le,lp⟩:=hLog v hv
      have H:=wind_eq (J:=γ) (q:=v) (L:=fun t:ℝ=>l (g t))
        (ld.continuousOn.comp (by fun_prop) (fun t _=>hG t)) (fun t _=>le _ (hG t))
      change l (g 1)-l (g 0)=2*π*I*wind γ v at H
      rw[show g 1=g 0+1 by simp[g,add_comm],lp _ (hG 0)] at H
      intro hzero;rw[hzero,mul_zero] at H
      exact two_pi_I_ne_zero (by linear_combination H)
    have hab:a≠b:=by intro he;rw[he,dist_self] at hSpan;linarith
    obtain ⟨x,hx,z,hz,hPhysical⟩:=actual_loop_wind_span hγ h01 hab (hWind a (by simp)) (hWind b (by simp))
    have hNear:dist (γ 0) (0:ℂ)≤1:=by
      rw[dist_zero_right]
      exact (mem_ball_zero_iff.1 (hY ((A.af i).maps (hG 0)))).le
    exact actual_ring_weighted_loop_length hγ hγ' hDerivative hδ
      (show (0:ℝ)∈Icc 0 1 by norm_num) hx hz hNear (hSpan.trans hPhysical)
  have H:=actual_embedded_ring_height_bound (a:=0) (b:=height) (R:=1+δ) (L:=δ/2)
    ht (by positivity) (half_pos hδ) hPBand hInject 0 hLength
  rw[sub_zero] at H
  have he:δ^2*h i≤8*π*(1+δ)^2:=by dsimp[height] at H;nlinarith
  exact (le_div_iff₀ (sq_pos_of_pos hδ)).2 (by nlinarith [he])

end GeneralMultibrot.ActualNormalizedFilledEnd
