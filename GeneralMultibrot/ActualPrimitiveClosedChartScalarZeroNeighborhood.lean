/- The actual finite eligible graph supplies zeros and orders on the
literal OO closure. An open neighborhood with precisely the same
permitted zeros follows from local analyticity and isolated zeros.
No extra graph or root census outside the closure is required.
Source only. -/
module
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric
namespace GeneralMultibrot.ActualPrimitiveClosedChartScalarZeroNeighborhood

/-- No analytic identity can start at a point in the closure
of a genuine open measured chart when its literal closure zeros
are contained in one finite candidate set. -/
theorem actual_closed_chart_finite_zeros_not_locally_identical
    {O:Set ℂ}(hO:IsOpen O)(Ψ:ℂ→ℂ)(C:Finset ℂ)
    (hZero:∀z∈closure O,Ψ z=0→z∈C):
    ∀z∈closure O,¬∀ᶠ w in 𝓝 z,Ψ w=0:=by
  intro z hz hEq
  obtain ⟨W,hW,hWo,hzW⟩:=_root_.mem_nhds_iff.1 hEq
  obtain ⟨w,hwW,hwO⟩:=_root_.mem_closure_iff.1 hz W hWo hzW
  obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.1 (hWo.inter hO) w ⟨hwW,hwO⟩
  have hC:ball w r⊆(C:Set ℂ):=by
    intro x hx
    exact hZero x (subset_closure (hBall hx).2) (hW (hBall hx).1)
  have hNe:(w+(r/2:ℝ):ℂ)≠w:=by
    intro h
    have h0:((r/2:ℝ):ℂ)=0:=by linear_combination h
    have h0':(r/2:ℝ)=0:=by exact_mod_cast h0
    linarith
  have hW2:(w+(r/2:ℝ):ℂ)∈ball w r:=by
    rw[mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith
  have hInf:(ball w r).Infinite:=
    (convex_ball w r).isPreconnected.infinite_of_nontrivial
      ⟨w,mem_ball_self hr,w+(r/2:ℝ),hW2,hNe.symm⟩
  exact hInf (C.finite_toSet.subset hC)

theorem actual_closed_chart_scalar_zero_neighborhood
    {K W:Set ℂ}(hW:IsOpen W)(hKW:K⊆W){Ψ A:ℂ→ℂ}
    (hΨ:AnalyticOnNhd ℂ Ψ W)(hA:ContinuousOn A W)
    (hAK:∀z∈K,A z≠0)
    (hIso:∀z∈K,¬∀ᶠ w in 𝓝 z,Ψ w=0)
    (C:Finset ℂ)(m:ℕ)
    (hZero:∀z∈K,Ψ z=0→z∈C∧∃k:ℕ,analyticOrderAt Ψ z=k∧k≤m):
    ∃V:Set ℂ,IsOpen V∧K⊆V∧V⊆W∧
      (∀z∈V,A z≠0)∧AnalyticOnNhd ℂ Ψ V∧
      (∀z∈V,¬∀ᶠ w in 𝓝 z,Ψ w=0)∧
      (∀z∈V,Ψ z=0→z∈C∧∃k:ℕ,analyticOrderAt Ψ z=k∧k≤m):=by
  classical
  let S:Set ℂ:={z|z∈W∧A z≠0∧(¬∀ᶠ w in 𝓝 z,Ψ w=0)∧
      (Ψ z=0→z∈C∧∃k:ℕ,analyticOrderAt Ψ z=k∧k≤m)}
  let V:=interior S
  have hKV:K⊆V:=by
    intro z hz
    apply mem_interior_iff_mem_nhds.2
    have hzW:=hKW hz
    have hAn:∀ᶠ w in 𝓝 z,A w≠0:=
      ((hA z hzW).continuousAt (hW.mem_nhds hzW)).eventually_ne (hAK z hz)
    have hLoc:∀ᶠ w in 𝓝 z,w≠z→Ψ w≠0:=by
      simpa only[mem_compl_iff,mem_singleton_iff] using
        eventually_nhdsWithin_iff.1 ((hΨ z hzW).eventually_eq_zero_or_eventually_ne_zero.resolve_left (hIso z hz))
    filter_upwards[hW.mem_nhds hzW,hAn,hLoc] with w hw hAw hLocw
    refine ⟨hw,hAw,?_,?_⟩
    · by_cases he:w=z
      · simpa only[he] using hIso z hz
      · intro hevent
        exact hLocw he hevent.self_of_nhds
    · intro he
      have hwz:w=z:=by
        by_contra hNe
        exact hLocw hNe he
      subst w
      exact hZero z hz he
  have hVS:V⊆S:=interior_subset
  have hVW:V⊆W:=fun z hz=>(hVS hz).1
  exact ⟨V,isOpen_interior,hKV,hVW,fun z hz=>(hVS hz).2.1,hΨ.mono hVW,
    fun z hz=>(hVS hz).2.2.1,fun z hz=>(hVS hz).2.2.2⟩

end GeneralMultibrot.ActualPrimitiveClosedChartScalarZeroNeighborhood
