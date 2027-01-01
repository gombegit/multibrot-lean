/- Uniform near-identity physical source matching (no global
choice of inverse on a multiply covered target collar). The
fixed nonzero derivative lower bound and Cauchy derivative control
on each reference disk yield this exact local inverse census.
SOURCE ONLY. -/
module
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Rouche
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function TauCeti
namespace GeneralMultibrot.ActualPrimitiveRegularDiskMatch
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_disk_match_lower {g:ℂ→ℂ}{z «λ»:ℂ}{r:ℝ}
    (hg:AnalyticOnNhd ℂ g (closedBall z r))
    (hD:∀w∈closedBall z r,‖deriv g w-«λ»‖≤‖«λ»‖/2):
    ∀u∈closedBall z r,∀v∈closedBall z r,
      ‖«λ»‖/2*‖u-v‖≤‖g u-g v‖:=by
  let h(w:ℂ):ℂ:=g w-«λ»*w
  have hdiff:∀w∈closedBall z r,DifferentiableAt ℂ h w:=fun w hw=>
    (hg w hw).differentiableAt.sub ((hasDerivAt_id w).const_mul «λ»).differentiableAt
  have hd:∀w∈closedBall z r,‖deriv h w‖≤‖«λ»‖/2:=by
    intro w hw
    have hder:=((hg w hw).differentiableAt.hasDerivAt.sub ((hasDerivAt_id w).const_mul «λ»)).deriv
    change ‖deriv (g - fun y => «λ» * id y) w‖≤‖«λ»‖/2
    rw[hder,mul_one]
    exact hD w hw
  intro u hu v hv
  have hh:=Convex.norm_image_sub_le_of_norm_deriv_le hdiff hd (convex_closedBall z r) hv hu
  have he:h u-h v=g u-g v-«λ»*(u-v):=by dsimp[h];ring
  rw[he] at hh
  have htri:‖«λ»*(u-v)‖≤‖g u-g v‖+‖g u-g v-«λ»*(u-v)‖:=by
    calc
      _ = ‖(g u-g v)-(g u-g v-«λ»*(u-v))‖:=by congr 1;ring
      _ ≤ _:=norm_sub_le _ _
  rw[norm_mul] at htri
  linarith

/-- Fixed-source branch is the single matching preimage in its own
reference disk; additional inverse sheets elsewhere are immaterial.
The displacement is strictly less than r/2, giving overlap room. -/
theorem actual_disk_match_unique {g:ℂ→ℂ}{z «λ» b:ℂ}{r:ℝ}
    (hr:0<r)(hLam:«λ»≠0)(hg:AnalyticOnNhd ℂ g (closedBall z r))
    (hD:∀w∈closedBall z r,‖deriv g w-«λ»‖≤‖«λ»‖/2)
    (hClose:‖g z-b‖<‖«λ»‖*r/4):
    ∃w∈ball z (r/2),g w=b∧
      ∀v∈closedBall z r,g v=b→v=w:=by
  have hLamp:=norm_pos_iff.2 hLam
  let h(w:ℂ):ℂ:=g w-«λ»*w
  have hdiff:∀w∈closedBall z r,DifferentiableAt ℂ h w:=fun w hw=>
    (hg w hw).differentiableAt.sub ((hasDerivAt_id w).const_mul «λ»).differentiableAt
  have hd:∀w∈closedBall z r,‖deriv h w‖≤‖«λ»‖/2:=by
    intro w hw
    have hder:=((hg w hw).differentiableAt.hasDerivAt.sub ((hasDerivAt_id w).const_mul «λ»)).deriv
    change ‖deriv (g - fun y => «λ» * id y) w‖≤‖«λ»‖/2
    rw[hder,mul_one]
    exact hD w hw
  let f(w:ℂ):ℂ:=«λ»*(w-z)
  let G(w:ℂ):ℂ:=g w-b
  have hf:AnalyticOnNhd ℂ f (closedBall z r):=fun w _=>analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have hG:AnalyticOnNhd ℂ G (closedBall z r):=fun w hw=>(hg w hw).sub analyticAt_const
  have hR:∀w∈sphere z r,‖f w-G w‖<‖f w‖:=by
    intro w hw
    have hwc:=sphere_subset_closedBall hw
    have hz: z∈closedBall z r:=mem_closedBall_self hr.le
    have hh:=Convex.norm_image_sub_le_of_norm_deriv_le hdiff hd (convex_closedBall z r) hz hwc
    have hwr:‖w-z‖=r:=by simpa[dist_eq_norm] using hw
    have he:f w-G w=-(h w-h z)+(b-g z):=by dsimp[f,G,h];ring
    rw[he]
    have hDel:‖-(h w-h z)+(b-g z)‖≤‖h w-h z‖+‖g z-b‖:=by
      simpa[norm_neg,norm_sub_rev] using norm_add_le (-(h w-h z)) (b-g z)
    have hF:‖f w‖=‖«λ»‖*r:=by simp[f,norm_mul,hwr]
    rw[hwr] at hh
    rw[hF]
    exact hDel.trans_lt (by nlinarith)
  obtain ⟨w,hw,hwe⟩:=(TauCeti.rouche_exists_eq_zero_iff hf hG hR).1
    ⟨z,mem_ball_self hr,by simp[f]⟩
  have hwb:g w=b:=sub_eq_zero.1 hwe
  have hwc:=ball_subset_closedBall hw
  have hlow:=actual_disk_match_lower hg hD w hwc z (mem_closedBall_self hr.le)
  rw[hwb,norm_sub_rev b (g z)] at hlow
  have hscale:‖w-z‖<r/2:=by
    by_contra hn
    have h1:(‖«λ»‖/2)*(r/2)≤(‖«λ»‖/2)*‖w-z‖:=
      mul_le_mul_of_nonneg_left (le_of_not_gt hn) (by positivity)
    linarith[h1.trans hlow]
  refine ⟨w,by simpa[dist_eq_norm] using hscale,hwb,?_⟩
  intro v hv hve
  have hvl:=actual_disk_match_lower hg hD v hv w hwc
  rw[hve,hwb,sub_self,norm_zero] at hvl
  have hvw:‖v-w‖=0:=le_antisymm ((nonpos_of_mul_nonpos_right hvl (half_pos hLamp))) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 hvw)

end GeneralMultibrot.ActualPrimitiveRegularDiskMatch
