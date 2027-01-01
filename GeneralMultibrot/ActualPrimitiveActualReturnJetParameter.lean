/- Literal common Taylor observations are analytic in the physical
parameter wherever the genuine scale is nonzero. There is no need to
assert analyticity at unrelated scale zeros in the parameter disk. -/
module
public import GeneralMultibrot.ActualPrimitiveInteriorCriticalAnchor
public import GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
public import Mathlib.Analysis.Complex.Liouville
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveInteriorCriticalAnchor
namespace GeneralMultibrot.ActualPrimitiveActualReturnJetParameter
set_option maxHeartbeats 3500000

/-- Exact joint holomorphy of the physical orbit. -/
theorem actual_iterate_joint_analytic (d p:ℕ):
    AnalyticOnNhd ℂ (fun q:ℂ × ℂ=>(criticalIter d q.1)^[p] q.2) univ:=by
  induction p with
  | zero =>
    simpa using (show AnalyticOnNhd ℂ (fun q:ℂ × ℂ=>q.2) univ from fun q _=>analyticAt_snd)
  | succ p ih =>
    intro q hq
    have h:=ih q hq
    simpa only [iterate_succ_apply',criticalIter] using! (h.pow d).add (analyticAt_fst (p:=q))

theorem actual_return_joint_analytic (d n:ℕ)(σ:ℂ):
    AnalyticOnNhd ℂ (fun q:ℂ × ℂ=>actualReturn d n σ q.1 q.2)
      ({c:ℂ|(scalePolynomial d n σ).eval c≠0}×ˢ(univ:Set ℂ)):=by
  intro q hq
  let A:=fun c:ℂ=>(scalePolynomial d n σ).eval c
  have hA:AnalyticAt ℂ (fun q:ℂ × ℂ=>A q.1) q:=
    (((scalePolynomial d n σ).differentiable.differentiableOn (s:=(univ:Set ℂ))).analyticOnNhd isOpen_univ q.1 (mem_univ _)).comp analyticAt_fst
  have hArg:AnalyticAt ℂ (fun q:ℂ × ℂ=>(q.1,q.2/A q.1)) q:=
    analyticAt_fst.prod (analyticAt_snd.div hA hq.1)
  have hOrbit:AnalyticAt ℂ (fun q:ℂ × ℂ=>(criticalIter d q.1)^[n+1] q.2) (q.1,q.2/A q.1):=
    actual_iterate_joint_analytic d (n+1) _ (mem_univ _)
  exact hA.mul (hOrbit.comp_of_eq hArg rfl)

theorem actual_return_jet_parameter_analytic (d n k:ℕ)(σ:ℂ):
    AnalyticOnNhd ℂ (fun c:ℂ=>iteratedDeriv k (actualReturn d n σ c) 0)
      {c:ℂ|(scalePolynomial d n σ).eval c≠0}:=by
  intro c hc
  let F:ℂ × ℂ→ℂ:=fun q=>actualReturn d n σ q.1 q.2
  have hF:=actual_return_joint_analytic d n σ
  have hJ:AnalyticAt ℂ (fun a:ℂ=>spatialJet F k (a,0)) c:=
    (actual_spatial_jet_analytic hF k (c,0) ⟨hc,mem_univ _⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hOpen:IsOpen {a:ℂ|(scalePolynomial d n σ).eval a≠0}:=
    isClosed_singleton.isOpen_compl.preimage (scalePolynomial d n σ).continuous
  apply hJ.congr
  filter_upwards[hOpen.mem_nhds hc] with a ha
  exact actual_spatial_jet_eq isOpen_univ hF ha k 0 (mem_univ _)

theorem actual_return_jet_cauchy_bound (d n k:ℕ)(σ c:ℂ)
    {r B:ℝ}(hr:0<r)(hB:∀z∈sphere (0:ℂ) r,‖actualReturn d n σ c z‖≤B):
    ‖iteratedDeriv k (actualReturn d n σ c) 0‖≤(k.factorial:ℝ)*B/r^k:=by
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
    (actual_return_holomorphic d n σ c).diffContOnCl hB

end GeneralMultibrot.ActualPrimitiveActualReturnJetParameter
