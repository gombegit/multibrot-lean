/- Asymptotic tangent at infinity is retained in an affine local-uniform
limit provided every map is holomorphic on one common exterior. The
proof uses the removable singularity at the inverse coordinate zero,
then the maximum modulus principle on a single fixed disk. It
therefore needs no uniform rate in the individual tangent estimates. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedLiftTangentOne
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.AbsMax
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveMarkedLiftTangentOne
namespace GeneralMultibrot.ActualPrimitiveTangentAffineLimit
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_tangent_one_affine_limit
    {F:ℕ→ℂ→ℂ}{ζ:ℂ}{R:ℝ}(hR:0<R)
    (hT:∀j,TangentOne (F j))
    (hHol:∀j,DifferentiableOn ℂ (F j) {z:ℂ|R<‖z‖})
    (hLim:TendstoLocallyUniformly F (fun z=>ζ*z) atTop):
    ζ=1:=by
  let r:ℝ:=1/(R+1)
  have hr:0<r:=by positivity
  have hInv(w:ℂ)(hw:‖w‖≤r)(hw0:w≠0):R<‖w⁻¹‖:=by
    have hn:0<‖w‖:=norm_pos_iff.2 hw0
    rw[norm_inv,←one_div]
    have h:‖w‖*(R+1)≤1:=(le_div_iff₀ (by positivity:0<R+1)).1 hw
    apply (lt_div_iff₀ hn).2
    nlinarith
  let G(j:ℕ)(w:ℂ):ℂ:=if w=0 then 1 else w*F j w⁻¹
  have hG0(j:ℕ):G j 0=1:=by simp[G]
  have hGc(j:ℕ):ContinuousAt (G j) 0:=by
    apply Metric.continuousAt_iff.2
    intro ε hε
    obtain ⟨S,hS,hFar⟩:=hT j ε hε
    refine ⟨1/(S+1),by positivity,?_⟩
    intro w hw
    by_cases he:w=0
    · subst w;simpa using hε
    have hn:0<‖w‖:=norm_pos_iff.2 he
    rw[dist_zero_right] at hw
    have hInvS:S<‖w⁻¹‖:=by
      rw[norm_inv,←one_div]
      have h:‖w‖*(S+1)<1:=(lt_div_iff₀ (by positivity:0<S+1)).1 hw
      apply (lt_div_iff₀ hn).2
      nlinarith
    rw[hG0,dist_eq_norm,show G j w=w*F j w⁻¹ from if_neg he]
    rw[mul_comm w,←div_inv_eq_mul]
    exact hFar _ hInvS
  have hGhj(j:ℕ)(w:ℂ)(hw:‖w‖≤r)(hw0:w≠0):DifferentiableAt ℂ (G j) w:=by
    have hD:DifferentiableAt ℂ (F j) w⁻¹:=
      (hHol j).differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hInv w hw hw0))
    have hD':DifferentiableAt ℂ (fun v:ℂ=>v*F j v⁻¹) w:=
      differentiableAt_id.mul (hD.comp w (differentiableAt_inv hw0))
    refine hD'.congr_of_eventuallyEq ?_
    filter_upwards[isClosed_singleton.isOpen_compl.mem_nhds hw0] with v hv
    exact if_neg hv
  have hGD(j:ℕ):DifferentiableOn ℂ (G j) (closedBall (0:ℂ) r):=by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    by_cases he:w=0
    · subst w
      apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ (hGc j)).differentiableAt
      filter_upwards[nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) hr),
        self_mem_nhdsWithin (s:=({0}:Set ℂ)ᶜ) (a:=0)] with w hw hne
      exact hGhj j w (mem_ball_zero_iff.1 hw).le hne
    · exact hGhj j w (mem_closedBall_zero_iff.1 hw) he
  have hUniform:TendstoUniformlyOn F (fun z=>ζ*z) atTop (sphere (0:ℂ) r⁻¹):=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere _ _)).1 hLim.tendstoLocallyUniformlyOn
  by_contra hn
  let δ:=‖1-ζ‖/2
  have hδ:0<δ:=half_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hn)))
  have hFar:=Metric.tendstoUniformlyOn_iff.1 hUniform (δ/r) (div_pos hδ hr)
  obtain ⟨j,hj⟩:=hFar.exists
  have hBoundary:∀w∈sphere (0:ℂ) r,‖G j w-ζ‖≤δ:=by
    intro w hw
    have hwN:‖w‖=r:=by simpa[dist_zero_right] using (mem_sphere.1 hw)
    have hw0:w≠0:=norm_ne_zero_iff.1 (by rw[hwN];exact hr.ne')
    have hS:w⁻¹∈sphere (0:ℂ) r⁻¹:=by rw[mem_sphere,dist_zero_right,norm_inv,hwN]
    rw[show G j w=w*F j w⁻¹ from if_neg hw0,
      show w*F j w⁻¹-ζ=w*(F j w⁻¹-ζ*w⁻¹) by field_simp[hw0] <;> ring,norm_mul,hwN]
    have h:=hj w⁻¹ hS
    rw[dist_comm,dist_eq_norm] at h
    calc
      r*‖F j w⁻¹-ζ*w⁻¹‖≤r*(δ/r):=mul_le_mul_of_nonneg_left h.le hr.le
      _=δ:=by field_simp[hr.ne']
  have hDiff:DiffContOnCl ℂ (fun w=>G j w-ζ) (ball (0:ℂ) r):=
    ⟨((hGD j).sub (differentiableOn_const ζ)).mono ball_subset_closedBall,
      ((hGD j).sub (differentiableOn_const ζ)).continuousOn.mono (by rw[closure_ball _ hr.ne'])⟩
  have hM:=Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    hDiff (fun w hw=>hBoundary w (by rwa[frontier_ball _ hr.ne'] at hw))
    (subset_closure (mem_ball_self hr))
  rw[hG0] at hM
  exact (not_le_of_gt (show δ<‖1-ζ‖ by dsimp[δ];exact half_lt_self (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hn))))) hM

end GeneralMultibrot.ActualPrimitiveTangentAffineLimit
