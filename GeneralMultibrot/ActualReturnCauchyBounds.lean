/- Physical Cauchy estimates and local return Lipschitz bounds from
the actual metric neighborhood; all are relative to its true scale. -/
module
public import GeneralMultibrot.ActualPhaseANormalReturnGeometry
public import Mathlib.Analysis.Complex.Liouville
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_return_cauchy_deriv {F:ℂ→ℂ}(hF:Differentiable ℂ F)
    {U K:Set ℂ}{p:ℂ}{r M:ℝ}(hr:0<r)
    (hBall:∀x∈K,closedBall x (4*r)⊆U)
    (hBound:∀z∈U,dist (F z) p≤M):
    ∀x∈K,∀z∈closedBall x (2*r),‖deriv F z‖≤M/r:=by
  intro x hx z hz
  let G:ℂ→ℂ:=fun w=>F w-p
  have hG:Differentiable ℂ G:=hF.sub_const _
  have hDer:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c:=z) (R:=r) hr
    hG.diffContOnCl (C:=M) (fun w hw=>by
      have hT:=dist_triangle w z x
      have hws:dist w z=r:=mem_sphere.1 hw
      have hzu:w∈closedBall x (4*r):=mem_closedBall.2 (by linarith [mem_closedBall.1 hz])
      simpa only [dist_eq_norm,G] using hBound _ (hBall x hx hzu))
  rw [show deriv G z=deriv F z by dsimp [G];rw [deriv_sub_const]] at hDer
  exact hDer

theorem actual_return_cauchy_second {F:ℂ→ℂ}(hF:Differentiable ℂ F)
    {U K:Set ℂ}{p:ℂ}{r M:ℝ}(hr:0<r)
    (hBall:∀x∈K,closedBall x (4*r)⊆U)
    (hBound:∀z∈U,dist (F z) p≤M):
    ∀x∈K,∀z∈closedBall x r,‖deriv (deriv F) z‖≤M/r/r:=by
  intro x hx z hz
  have hDF:Differentiable ℂ (deriv F):=
    differentiableOn_univ.1 (hF.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hDF.diffContOnCl
  intro w hw
  have hT:=dist_triangle w z x
  have hws:dist w z=r:=mem_sphere.1 hw
  exact actual_return_cauchy_deriv hF hr hBall hBound x hx w
    (mem_closedBall.2 (by linarith [mem_closedBall.1 hz]))

theorem actual_return_local_Lipschitz {F:ℂ→ℂ}(hF:Differentiable ℂ F)
    {U K:Set ℂ}{p:ℂ}{r M:ℝ}(hr:0<r)
    (hBall:∀x∈K,closedBall x (4*r)⊆U)
    (hBound:∀z∈U,dist (F z) p≤M):
    ∀x∈K,∀z∈closedBall x r,dist (F z) (F x)≤(M/r)*dist z x:=by
  intro x hx z hz
  simpa only [dist_eq_norm] using
    (convex_closedBall x r).norm_image_sub_le_of_norm_deriv_le
      (fun w _=>hF w)
      (fun w hw=>actual_return_cauchy_deriv hF hr hBall hBound x hx w
        (closedBall_subset_closedBall (by linarith) hw))
      (mem_closedBall_self hr.le) hz

theorem actual_return_local_deriv_Lipschitz {F:ℂ→ℂ}(hF:Differentiable ℂ F)
    {U K:Set ℂ}{p:ℂ}{r M:ℝ}(hr:0<r)
    (hBall:∀x∈K,closedBall x (4*r)⊆U)
    (hBound:∀z∈U,dist (F z) p≤M):
    ∀x∈K,∀z∈closedBall x r,‖deriv F z-deriv F x‖≤(M/r/r)*dist z x:=by
  intro x hx z hz
  have hDF:Differentiable ℂ (deriv F):=
    differentiableOn_univ.1 (hF.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn
  rw [dist_eq_norm]
  exact (convex_closedBall x r).norm_image_sub_le_of_norm_deriv_le
    (fun w _=>hDF w) (actual_return_cauchy_second hF hr hBall hBound x hx)
    (mem_closedBall_self hr.le) hz

end GeneralMultibrot.ActualCircleEnergySeparation
