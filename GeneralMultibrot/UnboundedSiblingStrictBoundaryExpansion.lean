/- Strict expansion at any genuine differentiable boundary fixed
point of a disk return fixing an attracting center. A direct
Schwarz-Pick argument removes the zero/nonzero multiplier split. -/
module
public import GeneralMultibrot.UnboundedCenterPick
public import GeneralMultibrot.RadialMarkStability
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingStrictBoundaryExpansion
open GeneralMultibrot.UnboundedCenterPick
set_option maxHeartbeats 2800000

theorem strict_boundary_fixed_deriv {G:ℂ→ℂ}
    (hG:DifferentiableOn ℂ G (ball 0 1)) (hMap:MapsTo G (ball 0 1) (ball 0 1))
    (h0:G 0=0) (hD0:‖deriv G 0‖<1)
    {b β:ℂ} (hb:‖b‖=1) (hFix:G b=b) (hDer:HasDerivAt G β b):
    1<‖β‖:=by
  let H:=dslope G 0
  have hH:DifferentiableOn ℂ H (ball 0 1):=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hG
  have hHm:∀ z:ℂ,‖z‖<1→‖H z‖≤1:=by
    intro z hz
    have h:=Complex.norm_dslope_le_div_of_mapsTo_ball hG
      (show MapsTo G (ball 0 1) (closedBall (G 0) 1) from by rw [h0];exact hMap.mono_right ball_subset_closedBall)
      (mem_ball_zero_iff.2 hz)
    simpa using h
  have hH0:H 0=deriv G 0:=by simp [H,dslope_same]
  have hHH0:‖H 0‖<1:=by rwa [hH0]
  let c:ℝ:=‖1-H 0‖/2
  have hc:0<c:=by
    apply div_pos _ (by norm_num)
    exact norm_pos_iff.2 (by intro he;have he':H 0=1:=(sub_eq_zero.1 he).symm;rw [he',norm_one] at hHH0;linarith)
  have hb0:b≠0:=norm_ne_zero_iff.1 (by rw [hb];exact one_ne_zero)
  let w:ℝ→ℂ:=fun r=>(r:ℂ)*b
  have hwLim:Tendsto w (𝓝[<] (1:ℝ)) (𝓝 b):=
    (by simpa [w] using (Complex.continuous_ofReal.continuousAt (x:=(1:ℝ))).tendsto.mul_const b : Tendsto w (𝓝 (1:ℝ)) (𝓝 b)).mono_left nhdsWithin_le_nhds
  have hGLim:Tendsto (fun r=>G (w r)) (𝓝[<] (1:ℝ)) (𝓝 b):=by simpa [hFix,Function.comp_def] using hDer.continuousAt.tendsto.comp hwLim
  have hRat:Tendsto (fun r=>G (w r)/w r) (𝓝[<] (1:ℝ)) (𝓝 1):=by
    have he:((fun r=>G (w r))/w)=(fun r=>G (w r)/w r):=rfl
    rw [←he]
    simpa only [div_self hb0] using hGLim.div hwLim hb0
  have hInt:∀ᶠ r:ℝ in 𝓝[<] (1:ℝ),r∈Ioo (1/2:ℝ) 1:=Ioo_mem_nhdsLT (by norm_num)
  have hNorm(r:ℝ)(hr:0≤r):‖w r‖=r:=by dsimp [w];rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,hb,mul_one]
  have hRatio(r:ℝ)(hr:0<r):H (w r)=G (w r)/w r:=by
    have hW0:w r≠0:=norm_ne_zero_iff.1 (by rw [hNorm r hr.le];exact hr.ne')
    dsimp [H];rw [dslope_of_ne _ hW0,slope_def_field,h0,sub_zero,sub_zero]
  have hHLim:Tendsto (fun r=>H (w r)) (𝓝[<] (1:ℝ)) (𝓝 1):=
    hRat.congr' (hInt.mono fun r hr=>(hRatio r (by linarith [hr.1])).symm)
  have hNear:∀ᶠ r:ℝ in 𝓝[<] (1:ℝ),c<‖H (w r)-H 0‖:=
    (hHLim.sub tendsto_const_nhds).norm.eventually_const_lt (by dsimp [c] at hc ⊢;linarith)
  have hLower:∀ᶠ r:ℝ in 𝓝[<] (1:ℝ),(1+c^2/4)*(1-r)≤‖G (w r)-b‖:=by
    filter_upwards [hInt,hNear] with r hr hC
    have hr0:0<r:=by linarith [hr.1]
    have hwr:‖w r‖<1:=by rw [hNorm r hr0.le];exact hr.2
    have hHN:=hHm _ hwr
    have hP:=pick' hH hHm hwr (show ‖(0:ℂ)‖<1 by simp)
    rw [sub_zero,hNorm r hr0.le,norm_zero] at hP
    norm_num at hP
    have hDef:0≤1-‖H (w r)‖^2:=by nlinarith [norm_nonneg (H (w r))]
    have h0Def:0≤1-‖H 0‖^2:=by nlinarith [norm_nonneg (H 0)]
    have hR2:0≤r^2:=sq_nonneg _
    have hR2' : r^2≤1:=by nlinarith [hr.2]
    have hPP:r^2*((1-‖H (w r)‖^2)*(1-‖H 0‖^2))≤1-‖H (w r)‖^2:=by
      calc _≤1*((1-‖H (w r)‖^2)*(1-‖H 0‖^2)):=mul_le_mul_of_nonneg_right hR2' (mul_nonneg hDef h0Def)
           _≤_:=by rw [one_mul];exact mul_le_of_le_one_right hDef (by nlinarith [sq_nonneg ‖H 0‖])
    have hPlo:c^2*(1-r^2)≤‖H (w r)-H 0‖^2*(1-r^2):=
      mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (H (w r)-H 0)]) (by linarith)
    have hI:=hPlo.trans (hP.trans hPP)
    have hI':c^2*(1-r)≤2*(1-‖H (w r)‖):=by
      have hA: c^2*(1-r)≤c^2*(1-r^2):=mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hr0.le (sub_nonneg.2 hr.2.le)]) (sq_nonneg _)
      have hB:1-‖H (w r)‖^2≤2*(1-‖H (w r)‖):=by nlinarith [sq_nonneg (1-‖H (w r)‖)]
      exact hA.trans (hI.trans hB)
    have hBnorm:‖G (w r)‖=r*‖H (w r)‖:=by
      rw [hRatio r hr0,norm_div,hNorm r hr0.le]
      field_simp [hr0.ne']
    have hDiff:=norm_sub_norm_le b (G (w r))
    rw [hb,hBnorm,norm_sub_rev] at hDiff
    have hRHalf:(1/2:ℝ)≤r:=hr.1.le
    have hMul: (1/2:ℝ)*(1-‖H (w r)‖)≤r*(1-‖H (w r)‖):=mul_le_mul_of_nonneg_right hRHalf (sub_nonneg.2 hHN)
    nlinarith
  have hWNe:∀ᶠ r:ℝ in 𝓝[<] (1:ℝ),w r≠b:=hInt.mono fun r hr he=>by
    have hh:=congrArg norm he
    rw [hNorm r (by linarith [hr.1]),hb] at hh
    exact hr.2.ne hh
  have hwWithin:Tendsto w (𝓝[<] (1:ℝ)) (𝓝[≠] b):=tendsto_nhdsWithin_iff.2 ⟨hwLim,hWNe⟩
  have hS: Tendsto (fun r=>‖slope G b (w r)‖) (𝓝[<] (1:ℝ)) (𝓝 ‖β‖):=
    (hDer.tendsto_slope.comp hwWithin).norm
  have hSlo:∀ᶠ r:ℝ in 𝓝[<] (1:ℝ),1+c^2/4≤‖slope G b (w r)‖:=by
    filter_upwards [hInt,hLower] with r hr h
    have hr0:0<r:=by linarith [hr.1]
    have he:w r-b=((r:ℂ)-1)*b:=by dsimp [w];ring
    rw [slope_def_field,hFix,norm_div,he,norm_mul,hb,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,
      norm_real,Real.norm_of_nonpos (by linarith [hr.2])]
    exact (le_div_iff₀ (by linarith [hr.2]:0< -(r-1))).2 (by linarith)
  have hFinal:=ge_of_tendsto hS hSlo
  exact (by positivity:0<c^2/4).trans_le (by linarith : c^2/4≤‖β‖-1) |> fun hh=>by linarith

end GeneralMultibrot.UnboundedSiblingStrictBoundaryExpansion
