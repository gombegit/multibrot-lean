/- Abstract scalar graph closure using compatible nested projectors.
No actual external-class projector is asserted here. The scalar graph is
independently given (e.g. actual_analytic_scalar_contraction_graph), and
the smaller residual chord and rank-one derivative must be genuine. -/
module
public import GeneralMultibrot.ActualPrimitiveAnalyticChordNonzero
public import Mathlib.Analysis.Analytic.Uniqueness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPrimitiveNestedScalarGraphRestrictedChord
set_option autoImplicit false
set_option maxHeartbeats 1700000
open GeneralMultibrot.ActualPrimitiveAnalyticChordNonzero
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Exact analytic scalar-graph residual. The chord identities are
not consequences of separate analyticity; they express compatibility
of the actual fixed-exterior class projectors on nested domains. -/
theorem actual_nested_scalar_residual_graph_restricted_chord
    {p:F}{a:ℝ}(ha:0<a)
    (U V:E→F)(R:F→G)(ν:F→L[ℂ]G)(hν:Injective ν)
    (hR:AnalyticAt ℂ R p)
    (hKer:∀ᶠ x in 𝓝 (0:E),fderiv ℂ R p (U x-V x)=0)
    (hUp:U 0=p)(hVp:V 0=p)
    (hU:AnalyticOnNhd ℂ U (ball (0:E) a))
    (hV:AnalyticOnNhd ℂ V (ball (0:E) a))
    (hComp:∀ᶠ x in 𝓝 (0:E),R (U x)-R (V x)=ν (U x-V x)):
    ∀x∈ball (0:E) a,U x=V x:=by
  let B:E→F:=fun x=>U x-V x
  have hAn:AnalyticOnNhd ℂ B (ball (0:E) a):=
    fun x hx=>(hU x hx).sub (hV x hx)
  have h0:(0:E)∈ball (0:E) a:=mem_ball_self ha
  have hGerm:B=ᶠ[𝓝 (0:E)] 0:=by
    by_contra hN
    -- A nonzero analytic germ has a complex line on which it is nonzero.
    have hN' : ¬ ∀ᶠ x in 𝓝 (0:E),B x=0:=hN
    have hEx:∃x∈ball (0:E) a,B x≠0:=by
      by_contra hn
      push_neg at hn
      have hball : ∀ᶠ y in 𝓝 (0:E), y ∈ ball (0:E) a := isOpen_ball.mem_nhds h0
      exact hN' (hball.mono fun y hy=>hn y hy)
    obtain ⟨x,hx,hxB⟩:=hEx
    let l:ℂ→E:=fun t=>t • x
    have hl:AnalyticAt ℂ l 0:=analyticAt_id.smul analyticAt_const
    have hl0:l 0=0:=zero_smul ℂ x
    have hlT:Tendsto l (𝓝 (0:ℂ)) (𝓝 (0:E)):=by
      simpa only [hl0] using hl.continuousAt.tendsto
    have hline:AnalyticOnNhd ℂ (B∘l) (ball (0:ℂ) (a/‖x‖)):=by
      have hx0:x≠0:=by intro he; subst x; simpa [B,hUp,hVp] using hxB
      intro t ht
      have htx:t • x∈ball (0:E) a:=by
        rw[mem_ball_zero_iff,norm_smul]
        apply (lt_div_iff₀ (norm_pos_iff.2 hx0)).1
        exact mem_ball_zero_iff.1 ht
      have hlA:AnalyticAt ℂ l t:=analyticAt_id.smul analyticAt_const
      exact (hAn (l t) htx).comp hlA
    have hx0:x≠0:=by intro he; subst x; simpa [B,hUp,hVp] using hxB
    have hrad:0<a/‖x‖:=div_pos ha (norm_pos_iff.2 hx0)
    have h1:(1:ℂ)∈ball (0:ℂ) (a/‖x‖):=by
      rw[mem_ball_zero_iff,norm_one,lt_div_iff₀ (norm_pos_iff.2 hx0),one_mul]
      exact mem_ball_zero_iff.1 hx
    have hnot:¬∀ᶠ t:ℂ in 𝓝 0,U (l t)-V (l t)=0:=by
      intro hz
      have hz' : (B∘l)=ᶠ[𝓝 (0:ℂ)] 0:=hz
      have he:=hline.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected (mem_ball_self hrad) hz' h1
      apply hxB
      simpa [Function.comp_def,l] using he
    let L:=fderiv ℂ R p
    let R₀:F→G:=fun z=>R z-L z
    have hR0:AnalyticAt ℂ R₀ p:=hR.sub (L.analyticAt p)
    have hD0:fderiv ℂ R₀ p=0:=by
      have hFun:R₀=R-(L:F→G):=by
        funext z
        simp only [R₀,Pi.sub_apply]
      have hDer:HasFDerivAt R₀ (L-L) p:=by
        rw[hFun]
        exact hR.differentiableAt.hasFDerivAt.sub L.hasFDerivAt
      rw[hDer.fderiv,sub_self]
    have hUL:Tendsto (U∘l) (𝓝 (0:ℂ)) (𝓝 p):=by
      rw[←hUp]
      exact ((hU 0 h0).continuousAt.tendsto.comp hlT)
    have hVL:Tendsto (V∘l) (𝓝 (0:ℂ)) (𝓝 p):=by
      rw[←hVp]
      exact ((hV 0 h0).continuousAt.tendsto.comp hlT)
    have hCurve:AnalyticAt ℂ (fun t=>U (l t)-V (l t)) 0:=by
      have hB:=hline 0 (mem_ball_self hrad)
      exact hB
    have hChord:∀ᶠ t:ℂ in 𝓝 0,
      R₀ (U (l t))-R₀ (V (l t))=ν (U (l t)-V (l t)):=by
      filter_upwards[hlT.eventually hComp,hlT.eventually hKer] with t ht hc
      have hKer':L (U (l t)-V (l t))=0:=hc
      change R (U (l t))-L (U (l t))-(R (V (l t))-L (V (l t)))=_
      rw[map_sub] at hKer'
      calc
        _ = (R (U (l t))-R (V (l t)))-(L (U (l t))-L (V (l t))) := by abel
        _ = _ := by rw[ht,hKer',sub_zero]
    exact (actual_analytic_chord_derivative_nonzero ν hν hR0 hUL hVL
      hCurve hnot hChord) hD0
  intro x hx
  exact sub_eq_zero.1 (hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected h0 hGerm hx)

end GeneralMultibrot.ActualPrimitiveNestedScalarGraphRestrictedChord
