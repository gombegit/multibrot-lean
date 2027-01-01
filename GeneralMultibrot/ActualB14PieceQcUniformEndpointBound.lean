/-  Uniform endpoint transport in the genuine fixed cover.
The only geometric input is the small connected physical image
alternative supplied by actual compact collars and the ambient
Lipschitz bump away from their ends. It is NOT a uniform QC
map or any assumed bound on disk lifts. -/
module
public import GeneralMultibrot.ActualB14PieceQcLocalLiftDisplacement
public import GeneralMultibrot.ActualB14PieceQcFiniteFiber
public import Mathlib.Analysis.Complex.CauchyIntegral
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex Bornology Filter
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualB14PieceQc
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 3500000

/-- Cauchy's estimate for a uniformly bounded cover on the
genuine compact part of the disk. -/
theorem actual_cover_inner_euclidean_Lipschitz
    {ρ M:ℝ}(hρ:ρ<1)(hM:0<M):
    ∃L:ℝ,0<L∧∀{p:ℂ→ℂ},DifferentiableOn ℂ p 𝔻→
      (∀z∈𝔻,‖p z‖≤M)→∀u∈closedBall (0:ℂ) ρ,∀v∈closedBall (0:ℂ) ρ,dist (p u) (p v)≤L*dist u v:=by
  let s:ℝ:=(1-ρ)/2
  have hs:0<s:=by dsimp[s];linarith
  refine ⟨M/s,div_pos hM hs,?_⟩
  intro p hp hBound u hu v hv
  have hSub:closedBall (0:ℂ) ρ⊆𝔻:=closedBall_subset_ball hρ
  have hDer(z:ℂ)(hz:z∈closedBall (0:ℂ) ρ):‖deriv p z‖≤M/s:=by
    have hSub':closedBall z s⊆𝔻:=by
      intro w hw
      have hT:=dist_triangle w z (0:ℂ)
      rw[dist_zero_right,dist_zero_right] at hT
      exact mem_ball_zero_iff.2 (by
        have h1:=mem_closedBall.1 hw
        have h2:=mem_closedBall_zero_iff.1 hz
        dsimp[s] at *;linarith)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs (hp.diffContOnCl_ball hSub')
      (fun w hw=>hBound w (hSub' (sphere_subset_closedBall hw)))
  rw[dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall (0:ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
    (fun z hz=>hp.differentiableAt (isOpen_ball.mem_nhds (hSub hz))) hDer hv hu

/-- A short hyperbolic step gives the indicated Euclidean step.
The only estimate used is |1-conj(x)y|≤2. -/
theorem actual_short_dd_euclidean {s:ℝ}(hs:0<s):
    ∃ε>0,∀x y:ℂ,‖x‖<1→‖y‖<1→dd x y≤ε→dist y x≤s/2:=by
  let a:ℝ:=min (s/4) (1/2)
  have ha:0<a:=lt_min (by positivity) (by norm_num)
  have ha1:a<1:=(min_le_right _ _).trans_lt (by norm_num)
  have haNorm:‖(a:ℂ)‖<1:=by rw[norm_real,Real.norm_of_nonneg ha.le];exact ha1
  let ε:=dd 0 (a:ℂ)
  have hε:0<ε:=by
    apply lt_of_le_of_ne (dd_nonneg (by simp) haNorm)
    intro h
    have he:=dd_eq_zero (show ‖(0:ℂ)‖<1 by simp) haNorm h.ge
    exact ha.ne' (by exact_mod_cast he.symm)
  refine ⟨ε,hε,?_⟩
  intro x y hx hy hxy
  have hpd:=pd_le_of_dd hx hy (by simp) haNorm hxy
  rw[pd_zero,norm_real,Real.norm_of_nonneg ha.le] at hpd
  have hden:0<‖1-conj x*y‖:=norm_pos_iff.2 (Pick.den_ne hx hy)
  have hden2:‖1-conj x*y‖≤2:=by
    apply (norm_sub_le _ _).trans
    rw[norm_one,norm_mul,RCLike.norm_conj]
    have hh:‖x‖*‖y‖≤1*1:=mul_le_mul hx.le hy.le (norm_nonneg _) zero_le_one
    linarith
  rw[pd] at hpd
  have h':‖x-y‖≤a*‖1-conj x*y‖:=(div_le_iff₀ hden).1 hpd
  rw[dist_comm,dist_eq_norm]
  exact h'.trans ((mul_le_mul_of_nonneg_left hden2 ha.le).trans (by
    have hA:a≤s/4:=min_le_left _ _;linarith))

/-- The small physical images of the compact based disk have
one of two actual behaviors: analytic, or inside the fixed
compact bump core.  This is the exact geometric intermediate
condition to be discharged by separated literal collar circles. -/
def LocalPieceAlternative (O V:Set ℂ)(H:ℂ→ℂ)(e δ L:ℝ):Prop:=
  ∀S:Set ℂ,S⊆O→IsPreconnected S→diam S≤e→
    DifferentiableOn ℂ H S∨
      ((∀z∈S,ball (H z) δ⊆V)∧∀z∈S,∀w∈S,dist (H z) (H w)≤L*dist z w)

theorem actual_uniform_piece_endpoint_bound
    {M C e δ L:ℝ}(hM:0<M)(hC:0≤C)(he:0<e)(hδ:0<δ)(hL:0≤L):
    ∃B:ℝ,∀{O V:Set ℂ}{p q H T:ℂ→ℂ},
      Univ O p→Univ V q→(∀z∈O,‖z‖≤M)→
      ContinuousOn H O→MapsTo H O V→
      ContinuousOn T 𝔻→MapsTo T 𝔻 𝔻→T 0=0→
      (∀z∈𝔻,q (T z)=H (p z))→LocalPieceAlternative O V H e δ L→
      ∀u:ℂ,‖u‖<1→dd 0 u≤C→dd 0 (T u)≤B:=by
  obtain ⟨R,hR,hNearR⟩:=norm_le_of_dd (R:=0) (S:=C) one_pos
  let ρ:=max R 0
  have hρ:ρ<1:=max_lt hR one_pos
  let ρ':ℝ:=(ρ+1)/2
  have hρ':ρ'<1:=by dsimp[ρ'];linarith
  have hρρ':ρ<ρ':=by dsimp[ρ'];linarith
  obtain ⟨L',hL',hLip⟩:=actual_cover_inner_euclidean_Lipschitz hρ' hM
  let s:ℝ:=min ((ρ'-ρ)/2) (min (e/(4*(L'+1))) (δ/(4*(L'+1)*(L+1))))
  have hs:0<s:=lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hsρ:s≤(ρ'-ρ)/2:=min_le_left _ _
  have hse:s≤e/(4*(L'+1)):=(min_le_right _ _).trans (min_le_left _ _)
  have hsδ:s≤δ/(4*(L'+1)*(L+1)):=(min_le_right _ _).trans (min_le_right _ _)
  have hsE:2*L'*s≤e:=by
    have h:= (le_div_iff₀ (by positivity :0<4*(L'+1))).1 hse
    nlinarith [mul_nonneg hL'.le hs.le]
  have hsD:L*L'*s≤δ/2:=by
    have h:= (le_div_iff₀ (by positivity :0<4*(L'+1)*(L+1))).1 hsδ
    nlinarith [mul_nonneg hL (mul_nonneg hL'.le hs.le),mul_nonneg hL hs.le,
      mul_nonneg hL'.le hs.le]
  obtain ⟨ε,hε,hShort⟩:=actual_short_dd_euclidean hs
  have hDD:0≤dd 0 (1/2:ℂ):=dd_nonneg (by simp) (by norm_num [norm_div])
  obtain ⟨B,hB⟩:=actual_bounded_based_lift_of_short_steps C hC hε _ hDD
  refine ⟨B,?_⟩
  intro O V p q H T hp hq hO hH hHm hT hTm hT0 hSq hCase
  apply hB T hTm hT0
  intro x y hx hy hxc hyc hxy
  have hxρ:‖x‖≤ρ:=(hNearR 0 x (by simp) hx hxc).trans (le_max_left _ _)
  have hBall:ball x s⊆closedBall (0:ℂ) ρ':=by
    intro z hz
    have h:=dist_triangle z x (0:ℂ)
    rw[dist_zero_right,dist_zero_right] at h
    exact mem_closedBall_zero_iff.2 (by linarith [mem_ball.1 hz])
  have hpBall:ball x s⊆𝔻:=hBall.trans (closedBall_subset_ball hρ')
  have hPbound:∀z∈𝔻,‖p z‖≤M:=fun z hz=>hO _ (hp.maps hz)
  let S:=p '' ball x s
  have hS:S⊆O:=image_subset_iff.2 (hp.maps.mono_left hpBall)
  have hSpre:IsPreconnected S:=(convex_ball x s).isPreconnected.image _ (hp.diff.continuousOn.mono hpBall)
  have hSdiam:diam S≤e:=by
    apply (Metric.diam_le_of_forall_dist_le (show 0≤2*L'*s by positivity) ?_).trans hsE
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    have hUV:dist u v≤2*s:=by linarith [dist_triangle u x v,mem_ball.1 hu,mem_ball.1 hv,dist_comm x v]
    exact (hLip hp.diff hPbound u (hBall hu) v (hBall hv)).trans (by
      have h:=mul_le_mul_of_nonneg_left hUV hL'.le
      linarith)
  have hyDist:dist y x≤s/2:=hShort x y hx hy hxy
  rcases hCase S hS hSpre hSdiam with hHol|⟨hTarget,hNear⟩
  · have hd:DifferentiableOn ℂ (H∘p) (ball x s):=
      hHol.comp (hp.diff.mono hpBall) (fun z hz=>mem_image_of_mem _ hz)
    exact actual_piece_holomorphic_short_lift hp hq hT hTm hHm hSq hs hpBall hd hyDist
  · have hxS:p x∈S:=mem_image_of_mem _ (mem_ball_self hs)
    have hn(z:ℂ)(hz:z∈ball x s):dist (H (p z)) (H (p x))≤δ/2:=by
      have h:=hNear _ (mem_image_of_mem _ hz) _ hxS
      have hP:=hLip hp.diff hPbound z (hBall hz) x (hBall (mem_ball_self hs))
      have hZ:dist z x≤s:=(mem_ball.1 hz).le
      exact h.trans ((mul_le_mul_of_nonneg_left (hP.trans (mul_le_mul_of_nonneg_left hZ hL'.le)) hL).trans (by
        rw[←mul_assoc];exact hsD))
    exact actual_piece_target_ball_short_lift hp hq hT hTm hH hSq hs hδ hpBall (hTarget _ hxS) hn
      (mem_ball.2 (hyDist.trans_lt (by linarith)))

end GeneralMultibrot.ActualB14PieceQc
