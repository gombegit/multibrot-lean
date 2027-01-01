/-
Jaswal, The size of primitive copies of the Multibrot sets and
local connectivity , DOI 10.5281/zenodo.25428419,
Lemma 4.2(a): disjointness of the physical intermediate phase
domains persists under the actual limiting Riemann charts.

This isolates the open-domain part of the global linked compactness
argument. There is no chosen weak chart at the limiting parameter,
no assumption of copy membership, and no uniform physical separation
premise. The limiting period is the same absolute period.
-/
module
public import GeneralMultibrot.ActualPrimitivePowerInverseRecovery
public import GeneralMultibrot.Parameters
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitivePowerInverseRecovery
namespace GeneralMultibrot.ActualPrimitiveOriginalPhaseLimits
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem local_uniform_inverse_disk_filter {ι:Type*}{l:Filter ι} {W:Set ℂ}(hW:IsOpen W)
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

/-- A moving point inside the limiting analytic target image enters
the nearby true target image, not merely its closure. -/
theorem actual_moving_point_eventually_in_chart_image
    {ι:Type*}{l:Filter ι}{W:Set ℂ}(hW:IsOpen W){g:ι→ℂ→ℂ}{g₀:ℂ→ℂ}
    (hg:∀j,DifferentiableOn ℂ (g j) W)(hgi:∀j,InjOn (g j) W)
    (hg₀:DifferentiableOn ℂ g₀ W)(hg₀i:InjOn g₀ W)
    (hConv:TendstoLocallyUniformlyOn g g₀ l W)
    {z₀:ℂ}(hz₀:z₀∈g₀ '' W){z:ι→ℂ}(hz:Tendsto z l (𝓝 z₀)):
    ∀ᶠ j in l,z j∈g j '' W:=by
  obtain ⟨u,hu,rfl⟩:=hz₀
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 (hW.mem_nhds hu)
  have hCl:closedBall u (r/2)⊆W:=(closedBall_subset_ball (half_lt_self hr)).trans hR
  obtain ⟨δ,hδ,hNear⟩:=local_uniform_inverse_disk_filter hW hg hgi hg₀ hg₀i
    hConv hu (half_pos hr) hCl
  filter_upwards[hNear,hz.eventually_mem (ball_mem_nhds _ hδ)] with j hj hjz
  exact image_mono (ball_subset_closedBall.trans hCl) (hj (z j) hjz).1

/-- Exact phase iterate in a moving global normalization, not a
postulated function of a limit point only. -/
def phase (d i:ℕ)(c A z:ℂ):ℂ:=A*orbitPoint d c (z/A) i

theorem actual_phase_moving_point_tendsto {ι:Type*}{l:Filter ι}{d i:ℕ}{c A z:ι→ℂ}{c₀ A₀ z₀:ℂ}
    (hc:Tendsto c l (𝓝 c₀))(hA:Tendsto A l (𝓝 A₀))(hA₀:A₀≠0)
    (hz:Tendsto z l (𝓝 z₀)):
    Tendsto (fun j=>phase d i (c j) (A j) (z j)) l
      (𝓝 (phase d i c₀ A₀ z₀)):=by
  have hArg:Tendsto (fun j=>z j/A j) l (𝓝 (z₀/A₀)):=hz.div hA hA₀
  have hF:Tendsto (fun j=>orbitPoint d (c j) (z j/A j) i) l
      (𝓝 (orbitPoint d c₀ (z₀/A₀) i)):=
    (continuous_orbitPoint_joint d i).continuousAt.tendsto.comp (hc.prodMk_nhds hArg)
  exact hA.mul hF

/-- The same fixed absolute phase images avoid the actual target in
the limit. No quantitative distance between their boundaries is
needed. The input charts are true source and target interiors. -/
theorem actual_normalized_primitive_phase_limit
    {ι:Type*}{l:Filter ι}[NeBot l]{d p:ℕ}{c A:ι→ℂ}{c₀ A₀:ℂ}
    (hc:Tendsto c l (𝓝 c₀))(hA:Tendsto A l (𝓝 A₀))(hA₀:A₀≠0)
    {u v:ι→ℂ→ℂ}{u₀ v₀:ℂ→ℂ}
    (hu:TendstoLocallyUniformlyOn u u₀ l (ball (0:ℂ) 1))
    (hv:TendstoLocallyUniformlyOn v v₀ l (ball (0:ℂ) 1))
    (hvd:∀j,DifferentiableOn ℂ (v j) (ball (0:ℂ) 1))
    (hvi:∀j,InjOn (v j) (ball (0:ℂ) 1))
    (hv₀d:DifferentiableOn ℂ v₀ (ball (0:ℂ) 1))
    (hv₀i:InjOn v₀ (ball (0:ℂ) 1))
    (hPhase:∀ᶠ j in l,∀i,0 < i → i < p → 
      Disjoint (phase d i (c j) (A j) '' (u j '' ball (0:ℂ) 1))
        (v j '' ball (0:ℂ) 1)):
    ∀i,0 < i → i < p → Disjoint (phase d i c₀ A₀ '' (u₀ '' ball (0:ℂ) 1))
      (v₀ '' ball (0:ℂ) 1):=by
  intro i hi hip
  apply Set.disjoint_left.2
  intro w hw hwt
  obtain ⟨x,⟨t,ht,rfl⟩,rfl⟩:=hw
  let z(j:ι):ℂ:=phase d i (c j) (A j) (u j t)
  have hz:Tendsto z l (𝓝 (phase d i c₀ A₀ (u₀ t))):=
    actual_phase_moving_point_tendsto hc hA hA₀ (hu.tendsto_at ht)
  have hNear:=actual_moving_point_eventually_in_chart_image isOpen_ball
    hvd hvi hv₀d hv₀i hv hwt hz
  have hBad:∀ᶠ j in l,False:=by
    filter_upwards[hPhase,hNear] with j hj hjz
    exact Set.disjoint_left.1 (hj i hi hip)
      (show z j∈phase d i (c j) (A j) '' (u j '' ball (0:ℂ) 1) from
        ⟨u j t,⟨t,ht,rfl⟩,rfl⟩) hjz
  exact hBad.exists.choose_spec

/-- Passing from a common normalization back to the ORIGINAL
parameter-plane physical domains introduces no additional
phase assumption. -/
theorem actual_phase_disjoint_of_normalized {d i:ℕ}{c A:ℂ}(hA:A≠0)
    {U V:Set ℂ}
    (h:Disjoint (phase d i c A '' ((fun z:ℂ=>A*z) '' U))
      ((fun z:ℂ=>A*z) '' V)):
    Disjoint ((criticalIter d c)^[i] '' U) V:=by
  apply Set.disjoint_left.2
  intro y hy hV
  obtain ⟨x,hx,rfl⟩:=hy
  have hLeft:A*((criticalIter d c)^[i] x)∈phase d i c A '' ((fun z:ℂ=>A*z) '' U):=by
    refine ⟨A*x,⟨x,hx,rfl⟩,?_⟩
    dsimp [phase,orbitPoint]
    have hAx:A*x/A=x:=by field_simp
    rw[hAx]
  exact Set.disjoint_left.1 h hLeft ⟨_,hV,rfl⟩

theorem actual_normalized_phase_disjoint_of_physical {d i:ℕ}{c A:ℂ}(hA:A≠0)
    {U V:Set ℂ}(h:Disjoint ((criticalIter d c)^[i] '' U) V):
    Disjoint (phase d i c A '' ((fun z:ℂ=>A*z) '' U))
      ((fun z:ℂ=>A*z) '' V):=by
  apply Set.disjoint_left.2
  intro y hy hV
  obtain ⟨x,⟨u,hu,rfl⟩,rfl⟩:=hy
  obtain ⟨v,hv,he⟩:=hV
  have hEq:v=(criticalIter d c)^[i] u:=by
    apply mul_left_cancel₀ hA
    dsimp only at he
    rw[he]
    change A*orbitPoint d c (A*u/A) i=A*orbitPoint d c u i
    rw[show A*u/A=u by field_simp]
  exact Set.disjoint_left.1 h ⟨u,hu,hEq.symm⟩ hv

/-- If an actual source maps into the target after p steps, avoiding
the target at every earlier positive phase implies mutual
disjointness of all absolute phases. -/
theorem actual_pairwise_primitive_phases_from_target_avoidance
    {d p:ℕ}{c:ℂ}{U V:Set ℂ}
    (hMap:MapsTo ((criticalIter d c)^[p]) U V)
    (hAvoid:∀i,0 < i → i < p → Disjoint ((criticalIter d c)^[i] '' U) V):
    ∀ i < p,∀ j < p,i≠j→Disjoint ((criticalIter d c)^[i] '' U)
      ((criticalIter d c)^[j] '' U):=by
  let F:=criticalIter d c
  have hLt:∀ i < p,∀ j < p,i < j → Disjoint (F^[i] '' U) (F^[j] '' U):=by
    intro i hi j hj hij
    apply Set.disjoint_left.2
    intro y hy hy'
    obtain ⟨x,hx,he⟩:=hy
    obtain ⟨z,hz,hf⟩:=hy'
    let r:=p-j
    have hrj:r+j=p:=Nat.sub_add_cancel hj.le
    have hri:0<r+i:=by dsimp[r];omega
    have hrip:r+i < p:=by dsimp[r];omega
    have hEq:F^[r+i] x=F^[p] z:=by
      rw[iterate_add_apply,he,←hrj,iterate_add_apply,hf]
    exact Set.disjoint_left.1 (hAvoid (r+i) hri hrip) ⟨x,hx,rfl⟩
      (hEq.symm ▸ hMap hz)
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact hLt i hi j hj h
  · exact (hLt j hj i hi h).symm

end GeneralMultibrot.ActualPrimitiveOriginalPhaseLimits
