/- Nonconstancy of the actual analytic inverse multiplier germ on the
uniform ordinary collar, including a disk containing an inactive co-root. -/
module
public import GeneralMultibrot.UnboundedActualRecordSplit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualSibling21
set_option maxHeartbeats 1000000

theorem actual_attachment_chart_nonconstant {d p:ℕ}{a ξ z:ℂ}{R:ℝ}(hR:0<R)
    {γ P:ℂ→ℂ}(hγz:γ a=z)(hμ:cycleMultiplier d a z p=ξ)(hγ:AnalyticAt ℂ γ a)
    (hInv:(P∘(fun c=>cycleMultiplier d c (γ c) p))=ᶠ[𝓝 a] id):
    ¬∃ v:ℂ,∀ w∈ball ξ R,P w=v:=by
  rintro ⟨v,hv⟩
  let μ:ℂ→ℂ:=fun c=>cycleMultiplier d c (γ c) p
  have hμa:μ a=ξ:=by dsimp [μ];rw [hγz,hμ]
  have hμC:ContinuousAt μ a:=(analyticAt_branch_multiplier hγ).continuousAt
  have hMap:∀ᶠ c in 𝓝 a,μ c∈ball ξ R:=hμC.tendsto.eventually (hμa.symm ▸ ball_mem_nhds ξ hR)
  have hEv:(fun c:ℂ=>id c)=ᶠ[𝓝 a](fun _=>v):=by
    filter_upwards [hInv,hMap] with c he hc
    exact he.symm.trans (hv _ hc)
  have hh:=hEv.deriv_eq
  simp at hh

end GeneralMultibrot.ActualSibling21
