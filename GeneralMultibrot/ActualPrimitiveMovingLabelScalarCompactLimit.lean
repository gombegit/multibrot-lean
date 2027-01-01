/- For the actual common-slice analytic residual family, pointwise convergence
and a common bound imply uniform convergence on every strictly inner
parameter disk (in particular its boundary circle). This invokes the
checked complex Schwarz equi-Lipschitz estimate, not compactness of a
Banach ball. SOURCE ONLY. -/
module
public import GeneralMultibrot.UnboundedPLYLinearize
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot.UnboundedPLYLin
namespace GeneralMultibrot.ActualPrimitiveMovingLabelScalarCompactLimit
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_bounded_pointwise_scalar_locally_uniform
    {U:Set ℂ}(hU:IsOpen U){f:ℕ→ℂ→ℂ}{g:ℂ→ℂ}{B:ℝ}(hB:0≤B)
    (hF:∀ᶠ j in atTop,DifferentiableOn ℂ (f j) U∧∀z∈U,‖f j z‖≤B)
    (hG:DifferentiableOn ℂ g U)
    (hPt:∀z∈U,Tendsto (fun j=>f j z) atTop (𝓝 (g z))):
    TendstoLocallyUniformlyOn f g atTop U:=by
  let k(j:ℕ)(z:ℂ):ℂ:=f j z-g z
  have hGbound(z:ℂ)(hz:z∈U):‖g z‖≤B:=
    le_of_tendsto (hPt z hz).norm (hF.mono fun j hj=>hj.2 z hz)
  have hk:∀ᶠ j in atTop,DifferentiableOn ℂ (k j) U∧∀z∈U,‖k j z‖≤2*B:=by
    filter_upwards[hF] with j hj
    refine ⟨hj.1.sub hG,fun z hz=>?_⟩
    exact (norm_sub_le _ _).trans (by linarith[hj.2 z hz,hGbound z hz])
  have hKpt:∀z∈U,Tendsto (fun j=>k j z) atTop (𝓝 0):=by
    intro z hz
    simpa[k] using (hPt z hz).sub (show Tendsto (fun _ : ℕ=>g z) atTop (𝓝 (g z)) from tendsto_const_nhds)
  rw[Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨r,hr,hrU⟩:=Metric.mem_nhds_iff.1 (hU.mem_nhds hx)
  let C:ℝ:=(2*(2*B)+1)/r
  have hC:0<C:=by dsimp[C];positivity
  have hL:=equiLipschitz_at hr (hk.mono fun j hj=>⟨hj.1.mono hrU,fun z hz=>hj.2 z (hrU hz)⟩)
  let η:=min r (ε/(2*C))
  have hη:0<η:=lt_min hr (by positivity)
  refine ⟨ball x η,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hη),?_⟩
  filter_upwards[hL,(hKpt x hx).eventually (ball_mem_nhds _ (half_pos hε))] with j hj hp z hz
  have hzR:z∈ball x r:=ball_subset_ball (min_le_left _ _) hz
  have hzD:dist z x<ε/(2*C):=(mem_ball.1 hz).trans_le (min_le_right _ _)
  have hMul:C*dist z x<ε/2:=by
    calc C*dist z x<C*(ε/(2*C)):=mul_lt_mul_of_pos_left hzD hC
      _=ε/2:=by field_simp
  have hD:dist (k j z) (k j x)≤C*dist z x:=hj z hzR
  have hp':dist (k j x) 0<ε/2:=mem_ball.1 hp
  have hTri:=dist_triangle (k j z) (k j x) 0
  have hSmall:‖k j z‖<ε:=by rw[dist_zero_right] at hTri;linarith
  simpa[k,dist_eq_norm,norm_sub_rev] using hSmall

theorem actual_bounded_pointwise_scalar_compact
    {U K:Set ℂ}(hU:IsOpen U)(hK:IsCompact K)(hKU:K⊆U)
    {f:ℕ→ℂ→ℂ}{g:ℂ→ℂ}{B:ℝ}(hB:0≤B)
    (hF:∀ᶠ j in atTop,DifferentiableOn ℂ (f j) U∧∀z∈U,‖f j z‖≤B)
    (hG:DifferentiableOn ℂ g U)
    (hPt:∀z∈U,Tendsto (fun j=>f j z) atTop (𝓝 (g z))):
    TendstoUniformlyOn f g atTop K:=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    ((actual_bounded_pointwise_scalar_locally_uniform hU hB hF hG hPt).mono hKU)

end GeneralMultibrot.ActualPrimitiveMovingLabelScalarCompactLimit
