/- Source-only, degree-independent analytic endpoint of the
primitive chart first-exit argument. The normalized RETURN MAP
(not only the normalized critical value) is observed at finitely
many fixed points. Compact normal-family recovery replaces
unrestricted polynomial sublevel root isolation. The actual
re-entry statement is a separate geometric hypothesis. -/
module
public import GeneralMultibrot.ActualPrimitiveCenterRadius
public import GeneralMultibrot.LittleCycleDynamics
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Montel.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveCenterRadius
namespace GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
set_option maxHeartbeats 3000000

/-- Literal all-degree coefficient-normalized return; evaluation
at 0 is the earlier normalized critical-value polynomial. -/
def actualReturn (d n:ℕ)(σ c:ℂ)(z:ℂ):ℂ:=
  let A:=(scalePolynomial d n σ).eval c
  A*((criticalIter d c)^[n+1]) (z/A)

theorem actual_return_holomorphic(d n:ℕ)(σ c:ℂ):
    Differentiable ℂ (actualReturn d n σ c):=by
  unfold actualReturn
  exact ((GeneralMultibrot.LittleCycleDynamics.iterate_holo d c (n+1)).comp
    (differentiable_id.div_const _)).const_mul _

theorem actual_return_at_zero(d n:ℕ)(σ c:ℂ):
    actualReturn d n σ c 0=(normalizedCriticalPolynomial d n σ).eval c:=by
  rw[normalizedCriticalPolynomial_eval]
  simp only[actualReturn,zero_div]
  rfl

/-- Real finite observation points tending to the critical origin.
They need not be coefficients in a Banach chart. Any nonzero sample
sequence in the chart tending to zero works. -/
theorem actual_finite_observation_frontier_separation
    {I:Type*}(d:ℕ)(n:I→ℕ)(σ:I→ℂ)(O:I→Set ℂ)
    (hO:∀i,IsOpen (O i))
    {U:Set ℂ}(hU:IsOpen U)(hUc:IsPreconnected U)(h0:(0:ℂ)∈U)
    {G:ℂ→ℂ}(hG:DifferentiableOn ℂ G U)
    (q:ℕ→ℂ)(hq:∀k,q k∈U)(hq0:∀k,q k≠0)(hqLim:Tendsto q atTop (𝓝 0))
    (B:ℝ)
    (hBound:∀i c,c∈frontier (O i)→∀z∈U,‖actualReturn d (n i) (σ i) c z‖≤B)
    (hReenter:∀ (w:ℕ→I)(c:ℕ→ℂ),
      (∀j,c j∈frontier (O (w j)))→
      TendstoLocallyUniformlyOn (fun j=>actualReturn d (n (w j)) (σ (w j)) (c j))
        G atTop U→∃j,c j∈O (w j)):
    ∃m:ℕ,∀i c,c∈frontier (O i)→
      ∃k<m+1, 1/((m:ℝ)+1)≤‖actualReturn d (n i) (σ i) c (q k)-G (q k)‖:=by
  by_contra h
  push Not at h
  choose w c hc hclose using h
  let F:ℕ→ℂ→ℂ:=fun m=>actualReturn d (n (w m)) (σ (w m)) (c m)
  have hFd:∀m,DifferentiableOn ℂ (F m) U:=
    fun m=>(actual_return_holomorphic d (n (w m)) (σ (w m)) (c m)).differentiableOn
  have hLB:TauCeti.IsLocallyBoundedOn F U:=
    TauCeti.isLocallyBoundedOn_def.2 fun K hK _=>⟨B,fun m z hz=>hBound (w m) (c m) (hc m) z (hK hz)⟩
  obtain ⟨φ,g,hφ,hgd,hlim⟩:=TauCeti.montel hU hFd hLB
  have hSample(k:ℕ):Tendsto (fun m=>F m (q k)) atTop (𝓝 (G (q k))):=by
    rw[Metric.tendsto_nhds]
    intro ε hε
    have ht:Tendsto (fun m:ℕ=>1/((m:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards[(ht.eventually_lt_const hε),eventually_ge_atTop k] with m hm hmk
    rw[dist_eq_norm]
    exact (hclose m k (by omega)).trans hm
  have hId(k:ℕ):g (q k)=G (q k):=
    tendsto_nhds_unique (hlim.tendsto_at (hq k))
      ((hSample k).comp hφ.tendsto_atTop)
  have hAccum:(0:ℂ)∈closure ({z|g z=G z}\{0}):=
    mem_closure_of_tendsto hqLim (Eventually.of_forall fun k=>⟨hId k,hq0 k⟩)
  have hEq:EqOn g G U:=
    (hgd.analyticOnNhd hU).eqOn_of_preconnected_of_mem_closure
      (hG.analyticOnNhd hU) hUc h0 hAccum
  have hlim':TendstoLocallyUniformlyOn
      (fun j=>actualReturn d (n (w (φ j))) (σ (w (φ j))) (c (φ j)))
      G atTop U:=hlim.congr_right hEq
  obtain ⟨j,hj⟩:=hReenter (fun j=>w (φ j)) (fun j=>c (φ j))
    (fun j=>hc (φ j)) hlim'
  exact ((hO _).frontier_eq ▸ hc (φ j)).2 hj

end GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
