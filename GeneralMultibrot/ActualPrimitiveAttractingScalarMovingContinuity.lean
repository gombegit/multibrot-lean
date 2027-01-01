/- The attracting part of the model corridor, including the center,
has genuine moving scalar residuals by subtracting the continuous
model multiplier. No moving family of external projections is
needed in this portion of the actual graph. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
public import GeneralMultibrot.ActualPrimitiveAttractingScalarGraphIncludingCenter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
namespace GeneralMultibrot.ActualPrimitiveAttractingScalarMovingContinuity
set_option maxHeartbeats 2100000

theorem actual_attracting_scalar_moving_uniform {Y:Type*}[TopologicalSpace Y]
    {y:Y}(u:ℕ→Y)(hu:Tendsto u atTop (𝓝 y))
    (M:ℂ→ℂ)(«λ»:Y→ℂ)(hLambdaArg:ContinuousAt «λ» y)(S:Set ℂ):
    TendstoUniformlyOn (fun j c=>M c-«λ» (u j)) (fun c=>M c-«λ» y) atTop S:=by
  rw[Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards[Metric.tendsto_nhds.1 (hLambdaArg.tendsto.comp hu) ε hε] with j hj c hc
  rw[dist_eq_norm,sub_sub_sub_cancel_left]
  simpa[dist_eq_norm] using hj

/-- Actual graph-zero equality and prescribed analytic weights pass
to every nearby attracting label by the same literal scalar. This
single family supplies both upper and lower bracketing, even when
the base center has order d−1 rather than order one. -/
theorem actual_attracting_scalar_moving_family {Y:Type*}[TopologicalSpace Y]
    [T2Space Y]{G:Set (Y × ℂ)}{y:Y}{c:ℂ}{r:ℝ}
    (M:ℂ→ℂ)(«λ»:Y→ℂ)(hLambdaArg:ContinuousAt «λ» y)
    (hM:AnalyticOnNhd ℂ M (closedBall c r))
    (m:Y→ℂ→ℕ)(N:Set Y)(hN:N∈𝓝 y)
    (hValid:∀v∈N,∀w∈closedBall c r,M w-«λ» v=0↔w∈Fiber G v)
    (hOrd:∀v∈N,∀w∈closedBall c r,w∈Fiber G v→
      analyticOrderNatAt (fun t=>M t-«λ» v) w=m v w)
    (u:ℕ→Y)(hu:Tendsto u atTop (𝓝 y)):
    TendstoUniformlyOn (fun j w=>M w-«λ» (u j)) (fun w=>M w-«λ» y) atTop (closedBall c r)∧
    (∀ᶠ j in atTop,AnalyticOnNhd ℂ (fun t=>M t-«λ» (u j)) (closedBall c r)∧
      (∀w∈closedBall c r,M w-«λ» (u j)=0↔w∈Fiber G (u j))∧
      (∀w∈closedBall c r,w∈Fiber G (u j)→
        analyticOrderNatAt (fun t=>M t-«λ» (u j)) w=m (u j) w)):=by
  refine ⟨actual_attracting_scalar_moving_uniform u hu M «λ» hLambdaArg _,?_⟩
  filter_upwards[hu.eventually_mem hN] with j hj
  exact ⟨hM.sub analyticOnNhd_const,hValid _ hj,hOrd _ hj⟩

end GeneralMultibrot.ActualPrimitiveAttractingScalarMovingContinuity
