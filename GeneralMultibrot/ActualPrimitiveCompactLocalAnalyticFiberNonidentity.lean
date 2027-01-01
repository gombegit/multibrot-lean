/- Compact fibers with an exact local analytic zero-set germ at every
point cannot contain any open subset. In particular the local
boundary scalar germ is nonidentically zero BEFORE proving a
multiplicity census. This removes the potential circularity of
assuming finite fibers in order to construct FixedResidual data. -/
module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.MetricSpace.Bounded
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
namespace GeneralMultibrot.ActualPrimitiveCompactLocalAnalyticFiberNonidentity

theorem actual_compact_local_analytic_fiber_nonidentity
    {K:Set ℂ}(hK:IsCompact K)
    (hLocal:∀z∈K,∃f:ℂ→ℂ,AnalyticAt ℂ f z∧
      ∀ᶠ w in 𝓝 z,f w=0↔w∈K):
    interior K=∅ ∧
    ∀z∈K,∀f:ℂ→ℂ,(∀ᶠ w in 𝓝 z,f w=0↔w∈K)→¬∀ᶠ w in 𝓝 z,f w=0:=by
  have hCl:closure (interior K)⊆K:=hK.isClosed.closure_subset_iff.2 interior_subset
  have hII:closure (interior K)⊆interior K:=by
    intro z hz
    by_contra hn
    obtain ⟨f,hf,hEq⟩:=hLocal z (hCl hz)
    have hNon:¬∀ᶠ w in 𝓝 z,f w=0:=by
      intro hZero
      exact hn (mem_interior_iff_mem_nhds.2 ((hEq.and hZero).mono (fun w hw=>hw.1.1 hw.2)))
    have hIso:∀ᶠ w in 𝓝[≠] z,f w≠0:=
      hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left hNon
    have hIso':∀ᶠ w in 𝓝 z,w≠z→f w≠0:=by
      simpa only[eventually_nhdsWithin_iff,mem_compl_iff,mem_singleton_iff] using hIso
    obtain ⟨w,hw,hei⟩:=mem_closure_iff_nhds.1 hz _ (hEq.and hIso')
    have hne:w≠z:=fun he=>hn (he ▸ hei)
    exact hw.2 hne (hw.1.2 (interior_subset hei))
  have hClosed:IsClosed (interior K):=by
    have he:closure (interior K)=interior K:=Subset.antisymm hII subset_closure
    rw[←he]
    exact isClosed_closure
  have hEmpty:interior K=∅:=by
    rcases isClopen_iff.1 ⟨hClosed,isOpen_interior⟩ with he|he
    · exact he
    · have hu:(univ:Set ℂ)⊆K:=he ▸ interior_subset
      have hku:K=univ:=Subset.antisymm (subset_univ K) hu
      exact False.elim (NormedSpace.unbounded_univ ℝ ℂ (hku ▸ hK.isBounded))
  refine ⟨hEmpty,?_⟩
  intro z hz f hEq hZero
  have hI:z∈interior K:=mem_interior_iff_mem_nhds.2 ((hEq.and hZero).mono (fun w hw=>hw.1.1 hw.2))
  rw[hEmpty] at hI
  exact hI

end GeneralMultibrot.ActualPrimitiveCompactLocalAnalyticFiberNonidentity
