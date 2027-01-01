/-
Actual all-degree normalization and conformal center-radius formula.
The normalized critical return is an explicit polynomial in the
parameter. Uses the genuine multiplier chart and actual branch
through the critical point, including d>2 where the ordinary
multiplier derivative itself vanishes. No parameter geometry assumed.
-/
module
public import GeneralMultibrot.MultiplierChartGlobal
public import GeneralMultibrot.RigidityQuantitative
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot GeneralMultibrot.CenterTransversality GeneralMultibrot.RigidityQuantitative
open scoped BigOperators Polynomial
namespace GeneralMultibrot.ActualPrimitiveCenterRadius
set_option maxHeartbeats 2500000

def scalePolynomial (d n:ℕ) (σ:ℂ):ℂ[X]:=
  C σ * ∏ j∈Finset.range n,parameterPolynomial ℂ d (j+1)

def normalizedCriticalPolynomial (d n:ℕ) (σ:ℂ):ℂ[X]:=
  scalePolynomial d n σ * parameterPolynomial ℂ d (n+1)

theorem scalePolynomial_eval (d n:ℕ) (σ c:ℂ):
    (scalePolynomial d n σ).eval c=
      σ*(∏j∈Finset.range n,criticalOrbit d c (j+1)):=by
  rw [scalePolynomial,eval_mul,eval_C]
  congr 1
  induction n with
  | zero=>simp
  | succ n ih=>rw [Finset.prod_range_succ,Finset.prod_range_succ,eval_mul,ih,eval_parameterPolynomial]

theorem normalizedCriticalPolynomial_eval (d n:ℕ) (σ c:ℂ):
    (normalizedCriticalPolynomial d n σ).eval c=
      (scalePolynomial d n σ).eval c*criticalOrbit d c (n+1):=by
  simp [normalizedCriticalPolynomial,eval_parameterPolynomial]

/-- The exact coefficient-normalizing scale, no ambiguous root
choice at a center. -/
theorem actual_scale_power (d n:ℕ)(hd:2≤d)(σ c:ℂ)
    (hσ:σ^(d-1)=(d:ℂ)^n):
    ((scalePolynomial d n σ).eval c)^(d-1)=
      (returnPolynomial d c (n+1)).coeff d:=by
  rw [scalePolynomial_eval]
  have h:=normalizing_factor_power d (by omega:1≤d) c σ n hσ
  have hEq:∀k:ℕ,criticalValue d c k=criticalOrbit d c k:=by
    intro k;induction k with
    | zero=>rfl
    | succ k ih=>rw [criticalValue,criticalOrbit_succ,ih]
  -- Match the same actual critical iterates.
  simpa only [hEq] using h

/-- Exact first-order parameter derivative at the center. -/
theorem actual_normalized_critical_derivative {d n:ℕ}{a σ:ℂ}
    (ha:criticalOrbit d a (n+1)=0):
    deriv (fun c=>(normalizedCriticalPolynomial d n σ).eval c) a=
      (scalePolynomial d n σ).eval a *
      deriv (fun c=>criticalOrbit d c (n+1)) a:=by
  have hP:HasDerivAt (fun c=>(scalePolynomial d n σ).eval c)
      (deriv (fun c=>(scalePolynomial d n σ).eval c) a) a:=
    (scalePolynomial d n σ).differentiableAt.hasDerivAt
  have hQ:HasDerivAt (fun c=>criticalOrbit d c (n+1))
      (deriv (fun c=>criticalOrbit d c (n+1)) a) a:=
    (differentiable_criticalOrbit d (n+1) a).hasDerivAt
  have h:=(hP.mul hQ).deriv
  rw [ha,mul_zero,zero_add] at h
  exact (show deriv (fun c=>(normalizedCriticalPolynomial d n σ).eval c) a=
    deriv (fun c=>(scalePolynomial d n σ).eval c*criticalOrbit d c (n+1)) a from by
      congr 1;funext c;exact normalizedCriticalPolynomial_eval d n σ c).trans h

/-- Chain multiplier at the actual branch expressed by the initial
point and the noncritical orbit product. -/
lemma cycleMultiplier_product_head (d n:ℕ)(c z:ℂ):
    cycleMultiplier d c z (n+1)=
      (d:ℂ)^(n+1)*(z*(∏j∈Finset.range n,orbitPoint d c z (j+1)))^(d-1):=by
  induction n with
  | zero=>simp [cycleMultiplier,orbitPoint_zero]
  | succ n ih=>
    rw [cycleMultiplier_succ,ih,Finset.prod_range_succ,pow_succ (d:ℂ)]
    simp only [mul_pow]
    ring

/-- The general-degree exact primitive center-radius identity
in power form; its constant depends on d alone. This holds for
every actual hyperbolic component (not just primitive ones). -/
theorem actual_center_normalized_radius {d n:ℕ}(hd:2≤d){c:ℂ}
    (C₀:HyperbolicMultiplierChart d (n+1) c)
    {σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n):
    let B:=fun t=>(normalizedCriticalPolynomial d n σ).eval t
    B C₀.center=0 ∧
      (d:ℝ)*(‖deriv B C₀.center‖*‖deriv C₀.ψ 0‖)^(d-1)=1:=by
  classical
  let a:=C₀.center
  let p:=n+1
  have ha:IsCenter d a p:=C₀.center_exact
  have hCenter:criticalOrbit d a p=0:=ha.periodic.2
  have hμ0:=ha.multiplier_zero hd
  have hμ1:cycleMultiplier d a 0 p≠1:=by rw [hμ0];exact zero_ne_one
  obtain ⟨γ,hγ0,hγ,hfix⟩:=exists_analytic_periodic_branch ha.periodic.2 hμ1
  have hγD:deriv γ a=deriv (fun t=>criticalOrbit d t p) a:=by
    have hder:=hγ.differentiableAt.hasDerivAt
    have he:=(hasDerivAt_moving_orbitPoint d p hder).unique
      (hder.congr_of_eventuallyEq hfix)
    rw [hγ0,hμ0,zero_mul,add_zero,←deriv_criticalOrbit] at he
    exact he.symm
  have h0:0∈ball (0:ℂ) 1:=mem_ball_self one_pos
  let ψ:=C₀.ψ
  have hψ0:ψ 0=a:=C₀.ψ_zero
  have hψ:=C₀.ψ_analytic _ h0
  let Z:=γ∘ψ
  have hZ0:Z 0=0:=by change γ (ψ 0)=0;rw [hψ0,hγ0]
  have hZ:AnalyticAt ℂ Z 0:=by
    apply AnalyticAt.comp (f:=ψ) (g:=γ) _ hψ
    rwa [hψ0]
  have hZD:deriv Z 0=deriv γ a*deriv ψ 0:=by
    change deriv (γ∘ψ) 0=_
    rw [deriv_comp]
    · rw [hψ0]
    · rw [hψ0];exact hγ.differentiableAt
    · exact hψ.differentiableAt
  have hL:a∈attractingPeriodLocus d p:=⟨0,ha,by rw [hμ0,norm_zero];norm_num⟩
  have hmCont:ContinuousAt (fun t=>cycleMultiplier d t (γ t) p) a:=
    (continuous_cycleMultiplier_joint d p).continuousAt.comp (continuousAt_id.prodMk hγ.continuousAt)
  have hmuSmall:∀ᶠ t in 𝓝 a,‖cycleMultiplier d t (γ t) p‖ < 1:=by
    apply hmCont.norm.eventually_lt continuousAt_const
    rw [hγ0,hμ0,norm_zero];exact zero_lt_one
  have hActual:∀ᶠ t in 𝓝 a,
      cycleMultiplier d t (γ t) p=attractingMultiplier d p t:=by
    filter_upwards [(isOpen_attractingPeriodLocus d p).mem_nhds hL,hfix,hmuSmall] with t ht htf htm
    exact (attractingMultiplier_eq_of_attracting hd ht ⟨ha.1,htf⟩ htm).symm
  have hψlim:Tendsto ψ (𝓝 0) (𝓝 a):=by rw [←hψ0];exact hψ.continuousAt.tendsto
  have hm:∀ᶠ w in 𝓝 (0:ℂ),
      cycleMultiplier d (ψ w) (Z w) p=w^(d-1):=by
    filter_upwards [hψlim.eventually hActual,isOpen_ball.mem_nhds h0] with w hw hwB
    exact hw.trans (C₀.normalize w hwB)
  let U:=dslope Z 0
  have hU0:U 0=deriv Z 0:=dslope_same Z 0
  have hU:ContinuousAt U 0:=continuousAt_dslope_same.2 hZ.differentiableAt
  have hUZ(w:ℂ):Z w=w*U w:=by
    have he:=sub_smul_dslope Z (0:ℂ) w
    simpa only [sub_zero,hZ0,smul_eq_mul] using he.symm
  let G(w:ℂ):ℂ:=∏j∈Finset.range n,orbitPoint d (ψ w) (Z w) (j+1)
  have hG:ContinuousAt G 0:=by
    have hG' (m:ℕ):ContinuousAt (fun w:ℂ=>∏j∈Finset.range m,orbitPoint d (ψ w) (Z w) (j+1)) 0:=by
      induction m with
      | zero=>simpa only [Finset.range_zero,Finset.prod_empty] using (continuousAt_const:ContinuousAt (fun _:ℂ=>(1:ℂ)) 0)
      | succ m ih=>
        simp only [Finset.prod_range_succ]
        exact ih.mul ((continuous_orbitPoint_joint d (m+1)).continuousAt.comp
          (hψ.continuousAt.prodMk hZ.continuousAt))
    exact hG' n
  have hG0:G 0=∏j∈Finset.range n,criticalOrbit d a (j+1):=by
    simp [G,hψ0,hZ0,criticalOrbit,orbitPoint]
  let V(w:ℂ):ℂ:=(d:ℂ)^p*(U w*G w)^(d-1)
  have hV:ContinuousAt V 0:=continuousAt_const.mul ((hU.mul hG).pow _)
  have hm' : ∀ᶠ w in 𝓝[≠] (0:ℂ),V w=1:=by
    filter_upwards [hm.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hne
    change w≠0 at hne
    have he:=cycleMultiplier_product_head d n (ψ w) (Z w)
    change cycleMultiplier d (ψ w) (Z w) p=(d:ℂ)^p*(Z w*G w)^(d-1) at he
    rw [hw] at he
    have hcan: w^(d-1)*V w=w^(d-1)*1:=by
      calc
        _=(d:ℂ)^p*(Z w*G w)^(d-1):=by
          rw [hUZ,mul_assoc,mul_pow]
          dsimp [V]
          ring
        _=w^(d-1):=he.symm
        _=_:=by rw [mul_one]
    exact mul_left_cancel₀ (pow_ne_zero _ hne) hcan
  have hV1:V 0=1:=tendsto_nhds_unique (hV.tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_const_nhds : Tendsto (fun _:ℂ=>(1:ℂ)) (𝓝[≠]0) (𝓝 1)).congr' (hm'.mono fun _ h=>h.symm))
  have hEq:(d:ℂ)*(deriv (fun t=>(normalizedCriticalPolynomial d n σ).eval t) a*deriv ψ 0)^(d-1)=1:=by
    rw [actual_normalized_critical_derivative (show criticalOrbit d a (n+1)=0 from hCenter),scalePolynomial_eval]
    dsimp [V] at hV1
    rw [hU0,hZD,hγD,hG0] at hV1
    rw [show p=n+1 from rfl,pow_succ] at hV1
    calc
      _=(d:ℂ)*(σ*(deriv (fun t=>criticalOrbit d t p) a*deriv ψ 0*
        (∏j∈Finset.range n,criticalOrbit d a (j+1))))^(d-1):=by
        congr 2;ring
      _=(d:ℂ)*((d:ℂ)^n*(deriv (fun t=>criticalOrbit d t p) a*deriv ψ 0*
        (∏j∈Finset.range n,criticalOrbit d a (j+1)))^(d-1)):=by rw [mul_pow,hσ]
      _=1:=by linear_combination hV1
  change (normalizedCriticalPolynomial d n σ).eval a=0 ∧
    (d:ℝ)*(‖deriv (fun t=>(normalizedCriticalPolynomial d n σ).eval t) a‖*‖deriv ψ 0‖)^(d-1)=1
  refine ⟨by rw [normalizedCriticalPolynomial_eval,hCenter,mul_zero],?_⟩
  have hEqN:=congrArg norm hEq
  simpa only [norm_mul,norm_pow,Complex.norm_natCast,norm_one] using hEqN

end GeneralMultibrot.ActualPrimitiveCenterRadius
