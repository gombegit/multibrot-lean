/- Analytic nontriviality as a germ (independently established from
actual varying model classes) yields one analytic line direction with
a nonzero finite-order residual. This does not infer nontriviality
from mere base membership in the target class. -/
module
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPrimitiveNontrivialResidualAnalyticLine
set_option maxHeartbeats 1100000
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem actual_analytic_nontrivial_germ_has_line [CompleteSpace F]
    {p:E}{B:E→F}(hB:AnalyticAt ℂ B p)
    (hNon:¬∀ᶠ q in 𝓝 p,B q=0):
    ∃v:E,AnalyticAt ℂ (fun t:ℂ=>B (p+t•v)) 0∧
      ¬∀ᶠ t:ℂ in 𝓝 0,B (p+t•v)=0:=by
  obtain ⟨δ,hδ,hδA⟩:=Metric.mem_nhds_iff.1 hB.eventually_analyticAt
  have hP:∃q∈ball p (δ/2),B q≠0:=by
    by_contra! h
    have hBall:∀ᶠ q in 𝓝 p,q∈ball p (δ/2):=ball_mem_nhds p (half_pos hδ)
    exact hNon (hBall.mono fun q hq=>h q hq)
  obtain ⟨q,hq,hBq⟩:=hP
  let v:=q-p
  let T:ℂ→E:=fun t=>p+t•v
  let b:=fun t:ℂ=>B (T t)
  have hT:AnalyticOnNhd ℂ T (ball (0:ℂ) 2):=by
    intro t _
    have h1:AnalyticAt ℂ (fun _ : ℂ=>p) t:=analyticAt_const
    have h2:AnalyticAt ℂ (fun t:ℂ=>t) t:=analyticAt_id
    have h3:AnalyticAt ℂ (fun _ : ℂ=>v) t:=analyticAt_const
    exact h1.add (h2.smul h3)
  have hTV:MapsTo T (ball (0:ℂ) 2) (ball p δ):=by
    intro t ht
    have hv:‖v‖<δ/2:=by simpa only[v,dist_eq_norm] using mem_ball.1 hq
    rw[mem_ball,dist_eq_norm,show T t-p=t•v by dsimp[T];abel,norm_smul]
    have ht':‖t‖<2:=mem_ball_zero_iff.1 ht
    calc
      ‖t‖*‖v‖≤2*‖v‖:=mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)
      _<δ:=by linarith
  have hb:AnalyticOnNhd ℂ b (ball (0:ℂ) 2):=fun t ht=>
    (hδA (hTV ht)).comp (hT t ht)
  have h0:(0:ℂ)∈ball (0:ℂ) 2:=mem_ball_self (by norm_num)
  refine ⟨v,hb 0 h0,?_⟩
  intro he
  have hEq:EqOn b (fun _=>0) (ball (0:ℂ) 2):=
    hb.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const)
      (convex_ball (0:ℂ) 2).isPreconnected h0 he
  have h1:(1:ℂ)∈ball (0:ℂ) 2:=by rw[mem_ball_zero_iff,norm_one];norm_num
  have h:=hEq h1
  have hT1:T 1=q:=by dsimp[T,v];rw[one_smul];abel
  change B (T 1)=0 at h
  exact hBq (hT1 ▸ h)

end GeneralMultibrot.ActualPrimitiveNontrivialResidualAnalyticLine

#print axioms GeneralMultibrot.ActualPrimitiveNontrivialResidualAnalyticLine.actual_analytic_nontrivial_germ_has_line
