/- Genuine physical periodic boundary point of a slow circle orbit.
No global Julia boundary extension or landing premise is used. -/
module
public import GeneralMultibrot.UnboundedSiblingBoundaryLinearization

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSiblingBoundaryMark
open GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
open GeneralMultibrot.UnboundedSiblingBoundaryLinearization
open GeneralMultibrot.UnboundedPLYLin
open GeneralMultibrot.UnboundedSiblingLocalRadialMark
open GeneralMultibrot.RationalRayLanding
set_option maxHeartbeats 3000000

/-- A normalized holomorphic disk conjugacy to a genuine polynomial
return transfers the slow circle multiplier to a genuine periodic
boundary mark, quantitatively. The local access is also retained. -/
theorem actual_physical_boundary_mark {k m q:ℕ} (hk:0<k) (hm:0<m) (hq:0<q)
    {c:ℂ} (P:Product k) {b:ℂ} (hb:‖b‖=1) (hFix:P.B^[q] b=b)
    {ψ:ℂ→ℂ} (hψ:DifferentiableOn ℂ ψ (ball 0 1))
    (hi:InjOn ψ (ball 0 1))
    (hK:MapsTo ψ (ball 0 1) (filledJuliaSet (k+1) c))
    (hConj:∀z∈ball (0:ℂ) 1,(criticalIter (k+1) c)^[m] (ψ z)=ψ (P.B^[q] z)):
    ∃ z:ℂ, (criticalIter (k+1) c)^[m] z=z ∧ z∈closure (ψ '' ball 0 1) ∧
      z∉ψ '' ball 0 1 ∧ ‖cycleMultiplier (k+1) c z m‖≤(P.densityIter b q)^5 ∧
      ∃ L:ℂ→ℂ,AnalyticAt ℂ L 0 ∧ L 0=b ∧
        Tendsto (fun t:ℝ=>ψ (L (-I*(t:ℂ)))) (𝓝[>] (0:ℝ)) (𝓝 z) := by
  let β:=P.densityIter b q
  let F:ℂ→ℂ:=(criticalIter (k+1) c)^[m]
  have hβ:1<β:=P.iterate_density_gt hk hb hq
  obtain ⟨L,hLA,hL0,hLD,hLEq,hSign⟩:=actual_boundary_coordinate hk hq P hb hFix
  obtain ⟨_,_,_,_,hLeft,_⟩:=exists_local_inverse hLA hL0 hLA.differentiableAt.hasDerivAt hLD
  obtain ⟨s,hs,hS⟩:=Metric.eventually_nhds_iff_ball.1
    (hLA.eventually_analyticAt.and (hLeft.and (hLEq.and hSign)))
  let r:= s/(4*(β+1))
  have hr:0<r:=by dsimp [r];positivity
  have hrS:2*r<s:=by
    dsimp [r]
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ (show 0<4*(β+1) by positivity)).2
    nlinarith [mul_pos hs (show 0<β by linarith)]
  let W:ℂ→ℂ:=fun w=> -I*((r:ℂ)*(w+1))
  have hW0:W (-1)=0:=by simp [W]
  have hWh:Differentiable ℂ W:=by dsimp [W];fun_prop
  have hWi:Injective W:=by
    intro x y h
    have he: (r:ℂ)*(x+1)=(r:ℂ)*(y+1):=mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) h
    exact add_right_cancel (mul_left_cancel₀ (by exact_mod_cast hr.ne') he)
  have hW (w:ℂ) (hw:w∈ball (0:ℂ) 1):W w∈ball 0 s ∧ (W w).im<0:=by
    have hN:‖w‖<1:=mem_ball_zero_iff.1 hw
    constructor
    · rw [mem_ball_zero_iff];dsimp [W];rw [norm_mul,norm_neg,norm_I,one_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
      have ht:‖w+1‖<2:=calc
        _≤‖w‖+‖(1:ℂ)‖:=norm_add_le _ _
        _<2:=by rw [norm_one];linarith
      exact (mul_lt_mul_of_pos_left ht hr).trans (by linarith)
    · have he:w.re+1>0:=by linarith [Complex.abs_re_le_norm w,neg_le_abs w.re]
      simp [W,Complex.mul_im,Complex.mul_re]
      nlinarith
  let f : ℂ → ℂ := fun w => ψ (L (W w))
  have hLdisk (w:ℂ)(hw:w∈ball (0:ℂ) 1):L (W w)∈ball 0 1:=mem_ball_zero_iff.2
    ((hS _ (hW w hw).1).2.2.2.2 (hW w hw).2)
  have hLd:DifferentiableOn ℂ L (ball 0 s):=fun w hw=>(hS w hw).1.differentiableAt.differentiableWithinAt
  have hf:DifferentiableOn ℂ f (ball 0 1):=
    hψ.comp (hLd.comp hWh.differentiableOn (fun w hw=>(hW w hw).1)) hLdisk
  have hfi:InjOn f (ball 0 1):=by
    intro x hx y hy he
    have he1:=hi (hLdisk x hx) (hLdisk y hy) he
    have hLx: _:= (hS _ (hW x hx).1).2.1
    have hLy: _:= (hS _ (hW y hy).1).2.1
    apply hWi
    rw [←hLx,←hLy,he1]
  have hfK:MapsTo f (ball 0 1) (filledJuliaSet (k+1) c):=fun w hw=>hK (hLdisk w hw)
  let B:ℝ→ℝ:=fun x=>β*(x+1)-1
  have hB0:B (-1)= -1:=by simp [B]
  have hBC:Continuous B:=by dsimp [B];fun_prop
  have hBD:HasDerivAt B β (-1):=by
    simpa [B] using (((hasDerivAt_id (-1:ℝ)).add_const 1).const_mul β).sub_const 1
  have hLocal:∀ᶠ x:ℝ in 𝓝[>] (-1:ℝ),F (f (x:ℂ))=f (B x:ℂ):=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (-1:ℝ)<0 by norm_num))] with x hx hx'
    have hx1:-1<x:=hx
    have hxD:(x:ℂ)∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonpos hx'.le]
      linarith
    change (criticalIter (k+1) c)^[m] (ψ (L (W x)))=ψ (L (W (B x)))
    rw [hConj _ (hLdisk _ hxD),(hS _ (hW _ hxD).1).2.2.1]
    congr 2
    dsimp [W,B,β]
    push_cast
    ring
  have hd:2≤k+1:=by omega
  obtain ⟨z,hz,hOut,hLand⟩:=radial_mark_lands_local hd hm hf hfi hfK hB0 hBD (zero_lt_one.trans hβ) hLocal
  have hD:=boundary_physical_multiplier_le_local hf hfi hOut hLand hz
    (hasDerivAt_orbitPoint (k+1) c z m) hBC.continuousOn hB0 hBD hβ hLocal
  have hcoord:Tendsto (fun x:ℝ=>L (W (x:ℂ))) (𝓝[>] (-1:ℝ)) (𝓝 b):=by
    have ht:Tendsto (fun x:ℝ=>W (x:ℂ)) (𝓝 (-1:ℝ)) (𝓝 0):=by
      have hh:Continuous (fun x:ℝ=>W (x:ℂ)):=hWh.continuous.comp Complex.continuous_ofReal
      simpa [hW0] using hh.continuousAt (x:=(-1:ℝ)) |>.tendsto
    simpa [Function.comp_def,hL0] using hLA.continuousAt.tendsto.comp (ht.mono_left nhdsWithin_le_nhds)
  have hClosure:z∈closure (ψ '' ball 0 1):=by
    apply mem_closure_of_tendsto hLand
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (-1:ℝ)<0 by norm_num))] with x hx hx'
    have hxD:(x:ℂ)∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonpos hx'.le]
      linarith [show -1<x from hx]
    exact ⟨_,hLdisk _ hxD,rfl⟩
  have hTrueOut:z∉ψ '' ball 0 1:=by
    rintro ⟨w,hw,he⟩
    have hwN:=mem_ball_zero_iff.1 hw
    let ρ:ℝ:=(1-‖w‖)/2
    have hρ:0<ρ:=by dsimp [ρ];linarith
    have hSub:ball w ρ⊆ball (0:ℂ) 1:=by
      intro a ha
      rw [mem_ball_iff_norm] at ha
      have hh:=norm_add_le (a-w) w
      rw [sub_add_cancel] at hh
      exact mem_ball_zero_iff.2 (by dsimp [ρ] at ha;linarith)
    have hDer:0<‖deriv ψ w‖:=norm_pos_iff.2
      (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hψ hi hw)
    have hq:=KoebeQuarter.quarter' hρ (hψ.mono hSub) (hi.mono hSub)
    have hT:= (Metric.tendsto_nhds.1 hLand _ (show 0<ρ*‖deriv ψ w‖/4 by positivity))
    have hNorm:=hcoord.norm.eventually_const_lt (show ‖w‖+ρ<‖b‖ by rw [hb];dsimp [ρ];linarith)
    obtain ⟨x,hx,hx',hxx,hxn⟩:=((show ∀ᶠ x:ℝ in 𝓝[>] (-1:ℝ),-1<x from self_mem_nhdsWithin).and
      ((show ∀ᶠ x:ℝ in 𝓝[>] (-1:ℝ),x<0 from nhdsWithin_le_nhds (Iio_mem_nhds (show (-1:ℝ)<0 by norm_num))).and (hT.and hNorm))).exists
    have hxD:(x:ℂ)∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonpos (show x<0 from hx').le]
      linarith [show -1<x from hx]
    have hfBall:f (x:ℂ)∈ball (ψ w) (ρ*‖deriv ψ w‖/4):=by rw [mem_ball,he];exact hxx
    obtain ⟨u,hu,huEq⟩:=hq hfBall
    have huL:=hi (hSub hu) (hLdisk _ hxD) huEq
    rw [huL,mem_ball_iff_norm] at hu
    have hn:=norm_add_le (L (W (x:ℂ))-w) w
    rw [sub_add_cancel] at hn
    linarith
  refine ⟨z,hz,hClosure,hTrueOut,hD,L,hLA,hL0,?_⟩
  have ht:Tendsto (fun t:ℝ=>t/r-1) (𝓝[>] (0:ℝ)) (𝓝[>] (-1:ℝ)):=tendsto_nhdsWithin_iff.2
    ⟨by
        have hh:Continuous (fun t:ℝ=>t/r-1):=by fun_prop
        simpa using hh.continuousAt (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),0<x from self_mem_nhdsWithin).mono (fun x hx=>by
        have hh:0<x:=hx
        change -1<x/r-1
        linarith [div_pos hh hr])⟩
  apply (hLand.comp ht).congr'
  filter_upwards [] with t
  change ψ (L (W ((t/r-1:ℝ):ℂ)))=ψ (L (-I*(t:ℂ)))
  congr 2
  dsimp [W]
  push_cast
  field_simp [hr.ne']
  <;> ring

end GeneralMultibrot.UnboundedActualSiblingBoundaryMark
