/- Reconstructed near-class inverse recovery for genuine univalent
analytic d-th-power factors. A Rouché comparison on actual interior
disks gives simultaneous value-neighborhood containment, not merely
pointwise convergence of an arbitrary inverse branch. -/
module
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Hurwitz
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Rouche
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Biholomorph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace GeneralMultibrot.ActualPrimitivePowerInverseRecovery
set_option maxHeartbeats 2800000

theorem actual_local_uniform_inverse_disk {W:Set ℂ}(hW:IsOpen W)
    {V:ℕ→ℂ→ℂ}{v:ℂ→ℂ}(hV:∀j,DifferentiableOn ℂ (V j) W)
    (hVi:∀j,InjOn (V j) W)(hv:DifferentiableOn ℂ v W)(hvi:InjOn v W)
    (hConv:TendstoLocallyUniformlyOn V v atTop W)
    {x:ℂ}(hx:x∈W){r:ℝ}(hr:0<r)(hrW:closedBall x r⊆W):
    ∃δ>0,∀ᶠ j in atTop,∀y∈ball (v x) δ,
      y∈V j '' ball x r∧invFunOn (V j) W y∈ball x r:=by
  let f:=fun z=>v z-v x
  have hFd:AnalyticOnNhd ℂ f (closedBall x r):=
    ((hv.sub_const _).analyticOnNhd hW).mono hrW
  have hNe:∀z∈sphere x r,f z≠0:=by
    intro z hz he
    have hEq:v z=v x:=sub_eq_zero.1 he
    have hZ:z=x:=hvi (hrW (sphere_subset_closedBall hz)) hx hEq
    exact ne_of_mem_sphere hz hr.ne' hZ
  obtain ⟨δ,hδ,hδle⟩:=TauCeti.exists_pos_le_norm_of_mem_sphere
    (hFd.continuousOn.mono sphere_subset_closedBall) hNe
  have hu:TendstoUniformlyOn V v atTop (sphere x r):=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere _ _)).1
      (hConv.mono (sphere_subset_closedBall.trans hrW))
  refine ⟨δ/4,by positivity,?_⟩
  filter_upwards[Metric.tendstoUniformlyOn_iff.1 hu (δ/4) (by positivity)] with j hj y hy
  have hy':‖y-v x‖<δ/4:=by simpa[dist_eq_norm] using hy
  let G:=fun z=>V j z-y
  have hGd:AnalyticOnNhd ℂ G (closedBall x r):=((hV j).sub_const _).analyticOnNhd hW |>.mono hrW
  have hR:∀z∈sphere x r,‖f z-G z‖<‖f z‖:=by
    intro z hz
    have h1:‖v z-V j z‖<δ/4:=by simpa[dist_eq_norm] using hj z hz
    have hEq:f z-G z=(v z-V j z)+(y-v x):=by dsimp[f,G];ring
    rw[hEq]
    exact (norm_add_le _ _).trans_lt (show ‖v z-V j z‖+‖y-v x‖<‖f z‖ by linarith[hδle z hz])
  obtain ⟨z,hz,hGz⟩:=(TauCeti.rouche_exists_eq_zero_iff hFd hGd hR).1
    ⟨x,mem_ball_self hr,sub_self _⟩
  have he:V j z=y:=sub_eq_zero.1 hGz
  have hInv:invFunOn (V j) W y=z:=by rw[←he];exact (hVi j).leftInvOn_invFunOn (hrW (ball_subset_closedBall hz))
  exact ⟨⟨z,hz,he⟩,hInv.symm▸hz⟩

/-- True image containment on every fixed compact part of the actual
limiting univalent-factor domain, including at the critical value. -/
theorem actual_inverse_factor_compact_image {W C:Set ℂ}(hW:IsOpen W)(hC:IsCompact C)(hCW:C⊆W)
    {V:ℕ→ℂ→ℂ}{v:ℂ→ℂ}(hV:∀j,DifferentiableOn ℂ (V j) W)(hVi:∀j,InjOn (V j) W)
    (hv:DifferentiableOn ℂ v W)(hvi:InjOn v W)(hConv:TendstoLocallyUniformlyOn V v atTop W):
    ∀ᶠ j in atTop,v '' C⊆V j '' W:=by
  have hN(x:C):∃δ>0,∀ᶠ j in atTop,ball (v x) δ⊆V j '' W:=by
    obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 (hW.mem_nhds (hCW x.2))
    have hR':closedBall (x:ℂ) (r/2)⊆W:=(closedBall_subset_ball (half_lt_self hr)).trans hR
    obtain ⟨δ,hδ,h⟩:=actual_local_uniform_inverse_disk hW hV hVi hv hvi hConv (hCW x.2) (half_pos hr) hR'
    exact ⟨δ,hδ,h.mono (fun j hj y hy=>image_mono (ball_subset_closedBall.trans hR') (hj y hy).1)⟩
  choose δ hδ hN using hN
  have hKC:IsCompact (v '' C):=hC.image_of_continuousOn (hv.continuousOn.mono hCW)
  have hCov:v '' C⊆⋃x:C,ball (v x) (δ x):=by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_iUnion.2 ⟨⟨x,hx⟩,mem_ball_self (hδ ⟨x,hx⟩)⟩
  obtain ⟨J,hJ⟩:=hKC.elim_finite_subcover (fun x:C=>ball (v x) (δ x)) (fun _=>isOpen_ball) hCov
  have hJev:∀ᶠ j in atTop,∀x∈J,ball (v x) (δ x)⊆V j '' W:=by
    rw[Filter.eventually_all_finset]
    exact fun x hx=>hN x
  filter_upwards[hJev] with j hj y hy
  obtain ⟨x,hx⟩:=mem_iUnion.1 (hJ hy)
  obtain ⟨hxJ,hy⟩:=mem_iUnion.1 hx
  exact hj x hxJ hy

/-- Actual local inverse charts converge to the identity after composition
with the true limiting factor; there is no global inverse outside the
actual images. -/
theorem actual_inverse_factor_locally_uniform {W:Set ℂ}(hW:IsOpen W)
    {V:ℕ→ℂ→ℂ}{v:ℂ→ℂ}(hV:∀j,DifferentiableOn ℂ (V j) W)(hVi:∀j,InjOn (V j) W)
    (hv:DifferentiableOn ℂ v W)(hvi:InjOn v W)(hConv:TendstoLocallyUniformlyOn V v atTop W):
    TendstoLocallyUniformlyOn (fun j=>invFunOn (V j) W∘v) id atTop W:=by
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε x hx
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 (hW.mem_nhds hx)
  let s:=min r ε/4
  have hs:0<s:=by dsimp[s];positivity
  have hsr:s<r:=(by dsimp[s];linarith [min_le_left r ε])
  have hsε:s<ε/2:=by dsimp[s];linarith [min_le_right r ε]
  have hsW:closedBall x s⊆W:=(closedBall_subset_ball hsr).trans hR
  obtain ⟨δ,hδ,hInv⟩:=actual_local_uniform_inverse_disk hW hV hVi hv hvi hConv hx hs hsW
  have hN:v⁻¹'ball (v x) δ∈𝓝 x:=((hv.differentiableAt (hW.mem_nhds hx)).continuousAt).eventually (ball_mem_nhds _ hδ)
  let U:=ball x (ε/2)∩v⁻¹'ball (v x) δ
  have hU:U∈𝓝[W] x:=nhdsWithin_le_nhds (inter_mem (ball_mem_nhds _ (half_pos hε)) hN)
  refine ⟨U,hU,hInv.mono (fun j hj y hy=>?_ )⟩
  have h1:= (hj (v y) hy.2).2
  change dist y (invFunOn (V j) W (v y))<ε
  exact (dist_triangle _ x _).trans_lt (by
    have h2:dist y x<ε/2:=hy.1
    have h3:dist x (invFunOn (V j) W (v y))<s:=by rwa[dist_comm]
    linarith)

end GeneralMultibrot.ActualPrimitivePowerInverseRecovery
