/- Every genuine Multibrot boundary point has distinct connected
model coefficients accumulating at it, without MLC or a
hyperbolicity-density assertion. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryLabelNonzero
public import GeneralMultibrot.ActualPrimitiveFiniteBoundaryExceptions
public import GeneralMultibrot.ActualParameterBoettcher
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualPrimitiveBoundaryLabelNonzero
open GeneralMultibrot.ActualPrimitiveFiniteBoundaryExceptions
namespace GeneralMultibrot.ActualPrimitiveDistinctBoundaryLabelActual
set_option maxHeartbeats 1000000

theorem actual_distinct_boundary_label_actual {d:ℕ}(hd:2≤d){a:ℂ}
    (ha:a∈frontier (multibrotSet d)):
    ∃c:ℕ→ℂ,(∀j,c j∈frontier (multibrotSet d))∧(∀j,c j≠a)∧Tendsto c atTop (𝓝 a):=by
  have hM:IsConnected (multibrotSet d):=(actual_parameter_chart_bij_and_connected d hd).2
  have hM0:(0:ℂ)∈interior (multibrotSet d):=
    mem_interior.2 ⟨ball (0:ℂ) (1/4),actual_small_parameter_ball d hd,isOpen_ball,mem_ball_self (by norm_num)⟩
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hM0)
  have hNon:(multibrotSet d).Nontrivial:=by
    let x:ℂ:=(r/2:ℝ)
    have hxB:x∈ball (0:ℂ) r:=by
      rw[mem_ball_zero_iff,show x=((r/2:ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      linarith
    have hx0:x≠0:=by
      change ((r/2:ℝ):ℂ)≠0
      exact_mod_cast (show (r/2:ℝ)≠0 by positivity)
    exact ⟨0,interior_subset hM0,x,hR hxB,Ne.symm hx0⟩
  have hDense:=actual_boundary_minus_finite_dense (isClosed_multibrotSet d) hM.isPreconnected
    hNon (finite_singleton a) ha
  obtain ⟨c,hc,hLim⟩:=mem_closure_iff_seq_limit.1 hDense
  exact ⟨c,fun j=>(hc j).1,fun j=>(hc j).2,hLim⟩

end GeneralMultibrot.ActualPrimitiveDistinctBoundaryLabelActual
