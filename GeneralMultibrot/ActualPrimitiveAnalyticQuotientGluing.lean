/- Removable finite-order chart quotient and transfer at multiple
zeros. The genuine scalar numerator is shared by all charts.
A simple-zero assumption is NOT needed for quotient comparison,
even at the point where both chart defining functions vanish. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteLeafMultiplicity
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.Order.OrderClosed
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualPrimitiveFiniteLeafMultiplicity
namespace GeneralMultibrot.ActualPrimitiveAnalyticQuotientGluing
set_option maxHeartbeats 2500000

/-- Exact glued analytic quotient. Local factorization supplies
the removable values at the genuine isolated zeros; all ordinary
points use the literal quotient. The resulting function is the
same across overlaps because multiplication equals the fixed
numerator, not because a local branch was selected independently. -/
theorem actual_glued_analytic_quotient {U:Set ℂ}(hU:IsOpen U){P N:ℂ→ℂ}
    (hP:AnalyticOnNhd ℂ P U)
    (hIso:∀x∈U,¬∀ᶠ z in 𝓝 x,P z=0)
    (hLocal:∀x∈U,∃q:ℂ→ℂ,AnalyticAt ℂ q x∧N=ᶠ[𝓝 x] fun z=>q z*P z):
    ∃Q:ℂ→ℂ,AnalyticOnNhd ℂ Q U∧(∀z∈U,Q z*P z=N z)∧
      (∀z∈U,P z≠0→Q z=N z/P z):=by
  classical
  choose q hq hprod using hLocal
  let Q(z:ℂ):ℂ:=if hz:z∈U then
    if P z=0 then q z hz z else N z/P z
    else 0
  have hdiv(z:ℂ)(hz:z∈U)(hn:P z≠0):Q z=N z/P z:=by simp[Q,hz,hn]
  have hProd(z:ℂ)(hz:z∈U):Q z*P z=N z:=by
    by_cases he:P z=0
    · have heq:Q z=q z hz z:=by simp[Q,hz,he]
      rw[heq]
      exact (hprod z hz).eq_of_nhds.symm
    · rw[hdiv z hz he,div_mul_cancel₀ _ he]
  refine ⟨Q,?_,hProd,hdiv⟩
  intro x hx
  have hNe:∀ᶠ z in 𝓝[≠] x,P z≠0:=
    ((hP x hx).eventually_eq_zero_or_eventually_ne_zero).resolve_left (hIso x hx)
  have hNe':∀ᶠ z in 𝓝 x,z≠x→P z≠0:=
    (eventually_nhdsWithin_iff.1 hNe).mono fun z hz hn=>hz hn
  have hEq:Q=ᶠ[𝓝 x] q x hx:=by
    filter_upwards[hU.mem_nhds hx,hprod x hx,hNe'] with z hz he hne
    by_cases hez:P z=0
    · have hz':z=x:=by by_contra h;exact hne h hez
      subst z
      simp[Q,hx,hez]
    · rw[hdiv z hz hez]
      exact (div_eq_iff hez).2 he
  exact (hq x hx).congr hEq.symm

/-- The holomorphic quotient can be filled from the actual finite
multiplicity bound of the denominator and the higher-order common
numerator. This is the exact no-poles statement. -/
theorem actual_glued_quotient_from_finite_orders {U:Set ℂ}(hU:IsOpen U)
    {P N:ℂ→ℂ}(hP:AnalyticOnNhd ℂ P U)(hN:AnalyticOnNhd ℂ N U)
    (hIso:∀x∈U,¬∀ᶠ z in 𝓝 x,P z=0)
    (hOrd:∀x∈U,∃n k:ℕ,analyticOrderAt P x=n∧analyticOrderAt N x=k∧n≤k):
    ∃Q:ℂ→ℂ,AnalyticOnNhd ℂ Q U∧(∀z∈U,Q z*P z=N z)∧
      (∀z∈U,P z≠0→Q z=N z/P z):=
  actual_glued_analytic_quotient hU hP hIso (fun x hx=>by
    obtain ⟨n,k,hn,hk,hnk⟩:=hOrd x hx
    exact actual_local_quotient_of_order_le (hP x hx) (hN x hx) hn hk hnk)

/-- If the genuine denominators satisfy |P₂|≤M|P₁| on an actual
common chart neighborhood, and both analytic Q functions multiply
to the SAME numerator there, then |Q₁|≤M|Q₂| at the comparison
point, including multiple or simultaneous zeros. Only the first
denominator must have an isolated zero or be nonzero locally. -/
theorem actual_compare_glued_quotients {P₁ P₂ Q₁ Q₂ N:ℂ→ℂ}{x:ℂ}{M:ℝ}
    (hP₁:AnalyticAt ℂ P₁ x)(hIso:¬∀ᶠ z in 𝓝 x,P₁ z=0)
    (hQ₁:ContinuousAt Q₁ x)(hQ₂:ContinuousAt Q₂ x)
    (h₁:∀ᶠ z in 𝓝 x,Q₁ z*P₁ z=N z)
    (h₂:∀ᶠ z in 𝓝 x,Q₂ z*P₂ z=N z)
    (hComp:∀ᶠ z in 𝓝 x,‖P₂ z‖≤M*‖P₁ z‖):
    ‖Q₁ x‖≤M*‖Q₂ x‖:=by
  have hNe:∀ᶠ z in 𝓝[≠] x,P₁ z≠0:=
    hP₁.eventually_eq_zero_or_eventually_ne_zero.resolve_left hIso
  have hIneq:∀ᶠ z in 𝓝[≠] x,‖Q₁ z‖≤M*‖Q₂ z‖:=by
    filter_upwards[hNe,h₁.filter_mono nhdsWithin_le_nhds,
      h₂.filter_mono nhdsWithin_le_nhds,hComp.filter_mono nhdsWithin_le_nhds] with z hz he hf hc
    have heq:‖Q₁ z‖*‖P₁ z‖=‖Q₂ z‖*‖P₂ z‖:=by
      rw[←norm_mul,←norm_mul,he,hf]
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hz)
    calc
      ‖Q₁ z‖*‖P₁ z‖=‖Q₂ z‖*‖P₂ z‖:=heq
      _≤‖Q₂ z‖*(M*‖P₁ z‖):=mul_le_mul_of_nonneg_left hc (norm_nonneg _)
      _=(M*‖Q₂ z‖)*‖P₁ z‖:=by ring
  exact le_of_tendsto_of_tendsto (hQ₁.norm.tendsto.mono_left nhdsWithin_le_nhds)
    ((hQ₂.norm.const_mul M).tendsto.mono_left nhdsWithin_le_nhds) hIneq
end GeneralMultibrot.ActualPrimitiveAnalyticQuotientGluing
