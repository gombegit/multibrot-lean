/- Use finite Taylor jets, rather than chart-dependent evaluation
points, in the physical return observations. Each chart may use its
own small source disk. Jets of every normalized return are intrinsic
and holomorphic in its actual parameter off the scale zero set. -/
module
public import GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped Classical
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
namespace GeneralMultibrot.ActualPrimitiveFiniteJetFrontierSeparation
set_option maxHeartbeats 4000000

theorem actual_iterated_jet_locally_uniform {ι:Type*}(l:Filter ι)
    {U:Set ℂ}(hU:IsOpen U){F:ι→ℂ→ℂ}{G:ℂ→ℂ}
    (hF:∀ᶠ i in l,DifferentiableOn ℂ (F i) U)
    (hLim:TendstoLocallyUniformlyOn F G l U)(k:ℕ):
    TendstoLocallyUniformlyOn (fun i=>iteratedDeriv k (F i)) (iteratedDeriv k G) l U:=by
  have hH(k:ℕ):∀ᶠ i in l,AnalyticOnNhd ℂ (iteratedDeriv k (F i)) U:=by
    induction k with
    | zero =>
      filter_upwards[hF] with i hi
      simpa using hi.analyticOnNhd hU
    | succ k ih =>
      filter_upwards[ih] with i hi
      rw[iteratedDeriv_succ]
      exact fun z hz=>(hi z hz).deriv
  induction k with
  | zero =>simpa using hLim
  | succ k ih =>
    simpa only[iteratedDeriv_succ,Function.comp_def] using
      ih.deriv ((hH k).mono fun i hi=>hi.differentiableOn) hU

theorem actual_eqOn_of_all_jets {U:Set ℂ}(hU:IsOpen U)(hUc:IsPreconnected U)
    {a:ℂ}(ha:a∈U){F G:ℂ→ℂ}
    (hF:DifferentiableOn ℂ F U)(hG:DifferentiableOn ℂ G U)
    (hEq:∀k,iteratedDeriv k F a=iteratedDeriv k G a):
    EqOn F G U:=by
  have hFa:=hF.analyticOnNhd hU
  have hGa:=hG.analyticOnNhd hU
  have hSub:AnalyticAt ℂ (fun z=>F z-G z) a:=(hFa a ha).sub (hGa a ha)
  have hOrder:analyticOrderAt (fun z=>F z-G z) a=⊤:=by
    apply ENat.eq_top_iff_forall_ge.2
    intro k
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hSub).2
    intro j hj
    rw[iteratedDeriv_fun_sub ((hFa a ha).contDiffAt) ((hGa a ha).contDiffAt),hEq j,sub_self]
  have hNear:F=ᶠ[𝓝 a]G:=by
    filter_upwards[analyticOrderAt_eq_top.1 hOrder] with z hz
    exact sub_eq_zero.1 hz
  exact hFa.eqOn_of_preconnected_of_eventuallyEq hGa hUc ha hNear

theorem actual_finite_jet_frontier_separation
    {I:Type*}(d:ℕ)(n:I→ℕ)(σ:I→ℂ)(O:I→Set ℂ)
    (hO:∀i,IsOpen (O i))
    {U:Set ℂ}(hU:IsOpen U)(hUc:IsPreconnected U)(h0:(0:ℂ)∈U)
    {G:ℂ→ℂ}(hG:DifferentiableOn ℂ G U)(B:ℝ)
    (hBound:∀i c,c∈frontier (O i)→∀z∈U,‖actualReturn d (n i) (σ i) c z‖≤B)
    (hReenter:∀ (w:ℕ→I)(c:ℕ→ℂ),
      (∀j,c j∈frontier (O (w j)))→
      TendstoLocallyUniformlyOn (fun j=>actualReturn d (n (w j)) (σ (w j)) (c j))
        G atTop U→∃j,c j∈O (w j)):
    ∃m:ℕ,∀i c,c∈frontier (O i)→
      ∃k<m+1,1/((m:ℝ)+1)≤
        ‖iteratedDeriv k (actualReturn d (n i) (σ i) c) 0-iteratedDeriv k G 0‖:=by
  by_contra h
  push Not at h
  choose w c hc hclose using h
  let F:ℕ→ℂ→ℂ:=fun m=>actualReturn d (n (w m)) (σ (w m)) (c m)
  have hFd:∀m,DifferentiableOn ℂ (F m) U:=
    fun m=>(actual_return_holomorphic d (n (w m)) (σ (w m)) (c m)).differentiableOn
  have hLB:TauCeti.IsLocallyBoundedOn F U:=
    TauCeti.isLocallyBoundedOn_def.2 fun K hK _=>⟨B,fun m z hz=>hBound (w m) (c m) (hc m) z (hK hz)⟩
  obtain ⟨φ,g,hφ,hgd,hlim⟩:=TauCeti.montel hU hFd hLB
  have hSample(k:ℕ):Tendsto (fun m=>iteratedDeriv k (F m) 0) atTop (𝓝 (iteratedDeriv k G 0)):=by
    rw[Metric.tendsto_nhds]
    intro ε hε
    have ht:Tendsto (fun m:ℕ=>1/((m:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards[(ht.eventually_lt_const hε),eventually_ge_atTop k] with m hm hmk
    rw[dist_eq_norm]
    exact (hclose m k (by omega)).trans hm
  have hId(k:ℕ):iteratedDeriv k g 0=iteratedDeriv k G 0:=
    tendsto_nhds_unique
      ((actual_iterated_jet_locally_uniform atTop hU (Eventually.of_forall fun j=>hFd (φ j)) hlim k).tendsto_at h0)
      ((hSample k).comp hφ.tendsto_atTop)
  have hEq:EqOn g G U:=actual_eqOn_of_all_jets hU hUc h0 hgd hG hId
  have hlim':TendstoLocallyUniformlyOn
      (fun j=>actualReturn d (n (w (φ j))) (σ (w (φ j))) (c (φ j)))
      G atTop U:=hlim.congr_right hEq
  obtain ⟨j,hj⟩:=hReenter (fun j=>w (φ j)) (fun j=>c (φ j))
    (fun j=>hc (φ j)) hlim'
  exact ((hO _).frontier_eq ▸ hc (φ j)).2 hj
end GeneralMultibrot.ActualPrimitiveFiniteJetFrontierSeparation
