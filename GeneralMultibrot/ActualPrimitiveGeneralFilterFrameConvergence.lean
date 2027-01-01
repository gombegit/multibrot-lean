/- Reconstructed near-class inverse recovery for genuine univalent
analytic d-th-power factors. A Rouché comparison on actual interior
disks gives simultaneous value-neighborhood containment, not merely
pointwise convergence of an arbitrary inverse branch. -/
module
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Hurwitz
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Rouche
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Biholomorph
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical Uniformity
namespace GeneralMultibrot.ActualPrimitiveGeneralFilterFrameConvergence
set_option maxHeartbeats 2800000
variable {ι:Type*}

theorem actual_filter_local_uniform_inverse_disk {l:Filter ι} {W:Set ℂ}(hW:IsOpen W)
    {V:ι→ℂ→ℂ}{v:ℂ→ℂ}(hV:∀j,DifferentiableOn ℂ (V j) W)
    (hVi:∀j,InjOn (V j) W)(hv:DifferentiableOn ℂ v W)(hvi:InjOn v W)
    (hConv:TendstoLocallyUniformlyOn V v l W)
    {x:ℂ}(hx:x∈W){r:ℝ}(hr:0<r)(hrW:closedBall x r⊆W):
    ∃δ>0,∀ᶠ j in l,∀y∈ball (v x) δ,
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
  have hu:TendstoUniformlyOn V v l (sphere x r):=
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
theorem actual_filter_inverse_factor_compact_image {l:Filter ι} {W C:Set ℂ}(hW:IsOpen W)(hC:IsCompact C)(hCW:C⊆W)
    {V:ι→ℂ→ℂ}{v:ℂ→ℂ}(hV:∀j,DifferentiableOn ℂ (V j) W)(hVi:∀j,InjOn (V j) W)
    (hv:DifferentiableOn ℂ v W)(hvi:InjOn v W)(hConv:TendstoLocallyUniformlyOn V v l W):
    ∀ᶠ j in l,v '' C⊆V j '' W:=by
  have hN(x:C):∃δ>0,∀ᶠ j in l,ball (v x) δ⊆V j '' W:=by
    obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 (hW.mem_nhds (hCW x.2))
    have hR':closedBall (x:ℂ) (r/2)⊆W:=(closedBall_subset_ball (half_lt_self hr)).trans hR
    obtain ⟨δ,hδ,h⟩:=actual_filter_local_uniform_inverse_disk hW hV hVi hv hvi hConv (hCW x.2) (half_pos hr) hR'
    exact ⟨δ,hδ,h.mono (fun j hj y hy=>image_mono (ball_subset_closedBall.trans hR') (hj y hy).1)⟩
  choose δ hδ hN using hN
  have hKC:IsCompact (v '' C):=hC.image_of_continuousOn (hv.continuousOn.mono hCW)
  have hCov:v '' C⊆⋃x:C,ball (v x) (δ x):=by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_iUnion.2 ⟨⟨x,hx⟩,mem_ball_self (hδ ⟨x,hx⟩)⟩
  obtain ⟨J,hJ⟩:=hKC.elim_finite_subcover (fun x:C=>ball (v x) (δ x)) (fun _=>isOpen_ball) hCov
  have hJev:∀ᶠ j in l,∀x∈J,ball (v x) (δ x)⊆V j '' W:=by
    rw[Filter.eventually_all_finset]
    exact fun x hx=>hN x
  filter_upwards[hJev] with j hj y hy
  obtain ⟨x,hx⟩:=mem_iUnion.1 (hJ hy)
  obtain ⟨hxJ,hy⟩:=mem_iUnion.1 hx
  exact hj x hxJ hy


def Joint (l:Filter ι) (F:ι→ℂ→ℂ)(G:ℂ→ℂ)(z:ℂ):Prop:=
  Tendsto (fun u:ι × ℂ =>F u.1 u.2) (l ×ˢ 𝓝 z) (𝓝 (G z))

theorem actual_filter_joint_local_on {l:Filter ι} {F:ι→ℂ→ℂ}{G:ℂ→ℂ}{U:Set ℂ}
    (hG:ContinuousOn G U)(h:∀z∈U,Joint l F G z):
    TendstoLocallyUniformlyOn F G l U:=by
  rw[tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have h1:Tendsto (fun u:ι × ℂ =>G u.2) (l ×ˢ 𝓝[U]z) (𝓝 (G z)):=
    (hG z hz).tendsto.comp tendsto_snd
  have h2:Tendsto (fun u:ι × ℂ =>F u.1 u.2) (l ×ˢ 𝓝[U]z) (𝓝 (G z)):=
    (h z hz).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  exact (h1.prodMk h2).mono_right (nhds_prod_eq.symm.le.trans (nhds_le_uniformity _))

theorem actual_filter_joint_of_locally_uniform_on_open {l:Filter ι} {F:ι→ℂ→ℂ}{G:ℂ→ℂ}{O:Set ℂ}
    (hO:IsOpen O)(hG:ContinuousOn G O)(hF:TendstoLocallyUniformlyOn F G l O):
    ∀z∈O,Joint l F G z:=by
  intro z hz
  have h: Tendsto (fun u:ι × ℂ =>(G u.2,F u.1 u.2)) (l ×ˢ 𝓝 z) (𝓤 ℂ):=
    hO.tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hF z hz
  have h1:Tendsto (fun u:ι × ℂ =>G u.2) (l ×ˢ 𝓝 z) (𝓝 (G z)):=
    (hG.continuousAt (hO.mem_nhds hz)).tendsto.comp tendsto_snd
  refine Metric.tendsto_nhds.2 fun ε hε=>?_
  filter_upwards[h (Metric.dist_mem_uniformity (half_pos hε)),
    Metric.tendsto_nhds.1 h1 (ε/2) (half_pos hε)] with u h2 h3
  have h2:dist (G u.2) (F u.1 u.2)<ε/2:=h2
  linarith[dist_triangle_left (F u.1 u.2) (G z) (G u.2)]


/-- The actual inverse of each nearby source chart exists on a fixed
neighborhood of the given limiting image point, and converges jointly
under the ambient product filter. -/
theorem actual_filter_source_inverse_joint {l:Filter ι} {f:ι→ℂ→ℂ}{f₀:ℂ→ℂ}{W:Set ℂ}
    (hW:IsOpen W)(hf:∀j,DifferentiableOn ℂ (f j) W)
    (hfi:∀j,InjOn (f j) W)(hf₀:DifferentiableOn ℂ f₀ W)
    (hf₀i:InjOn f₀ W)(hConv:TendstoLocallyUniformlyOn f f₀ l W)
    {u:ℂ}(hu:u∈W):
    Tendsto (fun q:ι × ℂ => invFunOn (f q.1) W q.2)
      (l ×ˢ 𝓝 (f₀ u)) (𝓝 u)∧
    (∀ᶠ q:ι × ℂ in l ×ˢ 𝓝 (f₀ u),q.2∈f q.1 ''W):=by
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 (hW.mem_nhds hu)
  have hR2:closedBall u (r/2)⊆W:=(closedBall_subset_ball (half_lt_self hr)).trans hR
  obtain ⟨δ,hδ,hNear⟩:=actual_filter_local_uniform_inverse_disk hW hf hfi hf₀ hf₀i hConv hu (half_pos hr) hR2
  have hImage:∀ᶠ q:ι × ℂ in l ×ˢ 𝓝 (f₀ u),q.2∈f q.1 ''W:=
    eventually_prod_iff.2 ⟨_,hNear,_,ball_mem_nhds _ hδ,fun {j} hj {y} hy=>
      image_mono (ball_subset_closedBall.trans hR2) (hj y hy).1⟩
  refine ⟨Metric.tendsto_nhds.2 ?_,hImage⟩
  intro ε hε
  let t:=min (r/2) (ε/2)
  have ht:0<t:=lt_min (half_pos hr) (half_pos hε)
  have htr:t<r:=(min_le_left _ _).trans_lt (half_lt_self hr)
  have htε:t<ε:=(min_le_right _ _).trans_lt (half_lt_self hε)
  have htW:closedBall u t⊆W:=(closedBall_subset_ball htr).trans hR
  obtain ⟨e,he,hLocal⟩:=actual_filter_local_uniform_inverse_disk hW hf hfi hf₀ hf₀i hConv hu ht htW
  exact eventually_prod_iff.2 ⟨_,hLocal,_,ball_mem_nhds _ he,fun {j} hj {y} hy=>
    (mem_ball.1 (hj y hy).2).trans htε⟩

/-- Exact original polynomial-like normalized returns converge on the
whole actual retained limiting source disk, not just at the marked
moving points. The resulting germ is exactly the one whose positive
model Green collar was constructed from the SAME charts. -/
theorem actual_filter_return_limit_on_retained_source {l:Filter ι} {d:ℕ}(hd:0<d)
    {F f g:ι→ℂ→ℂ}{f₀ g₀:ℂ→ℂ}
    (hf:∀j,DifferentiableOn ℂ (f j) (ball 0 1))
    (hfi:∀j,InjOn (f j) (ball 0 1))
    (hf₀:DifferentiableOn ℂ f₀ (ball 0 1))(hf₀i:InjOn f₀ (ball 0 1))
    (hfConv:TendstoLocallyUniformlyOn f f₀ l (ball 0 1))
    (hg₀:DifferentiableOn ℂ g₀ (ball 0 1))
    (hgConv:TendstoLocallyUniformlyOn g g₀ l (ball 0 1))
    {ω:ι→ℂ}{ω₀:ℂ}(hω₀:‖ω₀‖=1)(hω:Tendsto ω l (𝓝 ω₀))
    (hPower:∀j z,z∈ball (0:ℂ) 1→F j (f j z)=g j (ω j*z^d)):
    let U:=f₀ ''ball (0:ℂ) 1
    let G:=fun z:ℂ=>g₀ (ω₀*(invFunOn f₀ (ball 0 1) z)^d)
    IsOpen U∧DifferentiableOn ℂ G U∧TendstoLocallyUniformlyOn F G l U∧
      (∀C:Set ℂ,IsCompact C→C⊆U→∀ᶠ j in l,C⊆f j ''ball (0:ℂ) 1):=by
  let D:Set ℂ:=ball (0:ℂ) 1
  let U:=f₀ ''D
  let G:=fun z:ℂ=>g₀ (ω₀*(invFunOn f₀ D z)^d)
  have hUo:IsOpen U:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf₀ hf₀i
  have hInvMap:MapsTo (invFunOn f₀ D) U D:=by
    rintro _ ⟨u,hu,rfl⟩
    rw[hf₀i.leftInvOn_invFunOn hu]
    exact hu
  have hGd:DifferentiableOn ℂ G U:=by
    refine hg₀.comp (((DifferentiableOn.invFunOn hf₀ (show IsOpen D from isOpen_ball) hf₀i).pow d).const_mul ω₀) ?_
    intro z hz
    change ω₀*(invFunOn f₀ D z)^d∈ball (0:ℂ) 1
    rw[mem_ball_zero_iff,norm_mul,hω₀,one_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (hInvMap hz)) hd.ne'
  have hJoint:∀z∈U,Joint l F G z:=by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨hInv,hActual⟩:=actual_filter_source_inverse_joint isOpen_ball hf hfi hf₀ hf₀i hfConv hu
    have hv:ω₀*u^d∈D:=by
      change ω₀*u^d∈ball (0:ℂ) 1
      rw[mem_ball_zero_iff,norm_mul,hω₀,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hu) hd.ne'
    have hArg:Tendsto (fun q:ι × ℂ => ω q.1*(invFunOn (f q.1) D q.2)^d)
        (l ×ˢ 𝓝 (f₀ u)) (𝓝 (ω₀*u^d)):=
      (hω.comp tendsto_fst).mul (hInv.pow d)
    have hGJ:=actual_filter_joint_of_locally_uniform_on_open
      isOpen_ball hg₀.continuousOn hgConv _ hv
    have hLim:=hGJ.comp (tendsto_fst.prodMk hArg)
    have he:G (f₀ u)=g₀ (ω₀*u^d):=by dsimp[G];rw[hf₀i.leftInvOn_invFunOn hu]
    change Tendsto (fun q:ι × ℂ => F q.1 q.2) (l ×ˢ 𝓝 (f₀ u)) (𝓝 (G (f₀ u)))
    rw[he]
    apply hLim.congr'
    filter_upwards[hActual] with q hq
    obtain ⟨v,hv,heV⟩:=hq
    have hInvV:invFunOn (f q.1) D q.2=v:=by rw[←heV,(hfi q.1).leftInvOn_invFunOn hv]
    change g q.1 (ω q.1*(invFunOn (f q.1) D q.2)^d)=F q.1 q.2
    rw[hInvV,←heV,hPower q.1 v hv]
  have hConv:TendstoLocallyUniformlyOn F G l U:=
    actual_filter_joint_local_on hGd.continuousOn hJoint
  have hCompact:∀C:Set ℂ,IsCompact C→C⊆U→∀ᶠ j in l,C⊆f j ''D:=by
    intro C hC hCU
    let V:=invFunOn f₀ D ''C
    have hV:IsCompact V:=hC.image_of_continuousOn
      ((DifferentiableOn.invFunOn hf₀ (show IsOpen D from isOpen_ball) hf₀i).continuousOn.mono hCU)
    have hVD:V⊆D:=image_subset_iff.2 fun _ hz=>hInvMap (hCU hz)
    have hContain:=actual_filter_inverse_factor_compact_image isOpen_ball hV hVD hf hfi hf₀ hf₀i hfConv
    have hEq:f₀ ''V=C:=by
      ext z;constructor
      · rintro ⟨w,⟨v,hv,rfl⟩,he⟩
        have he':f₀ (invFunOn f₀ D v)=v:=hf₀i.bijOn_image.surjOn.rightInvOn_invFunOn (hCU hv)
        exact (he'.symm.trans he) ▸ hv
      · intro hz
        refine ⟨invFunOn f₀ D z,mem_image_of_mem _ hz,?_⟩
        exact hf₀i.bijOn_image.surjOn.rightInvOn_invFunOn (hCU hz)
    rwa[hEq] at hContain
  exact ⟨hUo,hGd,hConv,hCompact⟩


end GeneralMultibrot.ActualPrimitiveGeneralFilterFrameConvergence
