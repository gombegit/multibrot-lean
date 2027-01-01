/- Actual nested projector comparison established along every
convergent sequence in the literal domain balls yields the exact
neighborhood identity required for differentiating residuals.
No assumption of a common infinite-dimensional direction radius.
SOURCE ONLY. -/
module
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.MetricSpace.Basic
@[expose] public section
open Set Filter Topology Metric
namespace GeneralMultibrot.ActualPrimitiveCofinalNestedIdentities
set_option autoImplicit false

theorem actual_cofinal_nested_identity
    {E F:Type*}[MetricSpace E]{q₀:E}{A B:E→F}{P:Set E}
    (hP:P∈𝓝 q₀)
    (hSeq:∀p:ℕ→E,(∀j,p j∈P)→Tendsto p atTop (𝓝 q₀)→
      ∀ᶠ j in atTop,A (p j)=B (p j)):
    ∀ᶠ q in 𝓝 q₀,A q=B q:=by
  by_contra hn
  have hBad:∃ᶠ q in 𝓝 q₀,q∈P∧A q≠B q:=
    (not_eventually.1 hn).and_eventually hP |>.mono fun q hq=>⟨hq.2,hq.1⟩
  obtain ⟨p,hLim,hEach⟩:=exists_seq_forall_of_frequently hBad
  obtain ⟨j,hj⟩:=(hSeq p (fun j=>(hEach j).1) hLim).exists
  exact (hEach j).2 hj
end GeneralMultibrot.ActualPrimitiveCofinalNestedIdentities
