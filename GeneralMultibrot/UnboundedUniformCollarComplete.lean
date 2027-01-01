/-
Private GeneralMultibrot research development.
All-degree unconditional actual uniform regular component charts,
parent-child reciprocal logarithm parameter strip and both adjacent
component sides, plus genuine sibling hyperbolic component localization.
-/
module
public import GeneralMultibrot.UnboundedAnnularNoncriticality
public import GeneralMultibrot.UnboundedParentSide
public import GeneralMultibrot.UnboundedSiblingTLocalization

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedUniformCollarComplete
open Set Filter Topology Metric Complex Function
open UnboundedParameterChart UnboundedParentChildStrip UnboundedParentLocalInverse

/-- The full-width collar is genuinely uniform in period; both classical
metric and annular noncriticality inputs have actual checked proofs. -/
theorem actual_uniform_regular_component_collar {d : ℕ} (hd : 2≤d) :
    ∃ ε C : ℝ,0<ε ∧ 0<C ∧
      ∀ n : ℕ,∀ c : ℂ,c∈attractingPeriodLocus d n→∀ A : HyperbolicMultiplierChart d n c,
      ∃ Ψ : ℂ→ℂ,AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+ε)) ∧
        EqOn Ψ A.ψ (ball 0 1) ∧
        (∀ w∈ball (0:ℂ) (1+ε),‖Ψ w-A.ψ 0‖≤C*‖deriv A.ψ 0‖) ∧
        (∀ w : ℂ,‖w‖≤1+ε/2→‖deriv Ψ w‖≤(4*C/ε)*‖deriv A.ψ 0‖) ∧
        (∀ x∈connectedComponentIn (hyperbolicLocus d) c,∀ y∈connectedComponentIn (hyperbolicLocus d) c,
          ‖x-y‖≤2*C*‖deriv A.ψ 0‖) ∧
        (∀ w∈ball (0:ℂ) (1+ε),deriv Ψ w=0→w^(d-1)=1 ∧ deriv (deriv Ψ) w≠0) :=
  UnboundedGlobalCollar.actual_uniform_global_component_collar_regular
    UnboundedPunctureCharts.actual_cuspUniformization
    UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hd
    (UnboundedA2.actual_uniform_annular_noncriticality hd)

/-- Actual two-sided marked parameter strip at every genuine attachment. -/
theorem actual_uniform_satellite_parameter_strip {d : ℕ} (hd : 2≤d) :
    ∃ r B η C : ℝ,0<r ∧ 0<B ∧ 0<η ∧ 0<C ∧
      ∀ p k : ℕ,2≤k →∀ cPar cChild : ℂ,
      cPar∈attractingPeriodLocus d p→cChild∈attractingPeriodLocus d (p*k) →
      ∀ (APar : HyperbolicMultiplierChart d p cPar) (AChild : HyperbolicMultiplierChart d (p*k) cChild),
      ∀ (FPar FChild : ℂ→ℂ),
      ContinuousOn FPar (closedBall (0:ℂ) 1) → EqOn FPar APar.ψ (ball 0 1) →
      ContinuousOn FChild (closedBall (0:ℂ) 1) → EqOn FChild AChild.ψ (ball 0 1) →
      ∀ ζ : ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→FChild 1=FPar ζ→
      ∃ Ψ P I Z : ℂ→ℂ,Ψ ζ=FPar ζ ∧ P 1=FChild 1 ∧
        EqOn Ψ APar.ψ (ball 0 1) ∧ AnalyticOnNhd ℂ P (ball 1 η) ∧
        AnalyticOnNhd ℂ Z (ball 1 η) ∧ Z 1=0 ∧ deriv Z 1= -1 ∧
        (∀ μ∈ball (1:ℂ) η,
          Ψ (I (P μ))=P μ ∧
          Z μ=((d-1:ℕ):ℂ)*(k:ℂ)^2*Complex.log (I (P μ)/ζ) ∧
          ‖Z μ‖≤C*‖μ-1‖ ∧
          (Z μ).re=((d-1:ℕ):ℝ)*(k:ℝ)^2*Real.log ‖I (P μ)‖) ∧
        (∀ w∈ball (0:ℂ) r,w≠0 →
          P (Complex.exp w)∉connectedComponentIn (hyperbolicLocus d) cPar →
          P (Complex.exp w)∉connectedComponentIn (hyperbolicLocus d) cChild →
          0≤(T w).im ∧ (T w).im≤B) :=
  UnboundedParentChildStrip.actual_uniform_satellite_parameter_strip hd
    (UnboundedA2.actual_uniform_annular_noncriticality hd)

/-- Actual child/previous-parent interior tests; uniform strip constants. -/
theorem actual_uniform_satellite_parameter_sides {d : ℕ} (hd : 2≤d) :
    ∃ r B R t M : ℝ,0<r ∧ 0<B ∧ 0<R ∧ 0<t ∧ 0<M ∧
      ∀ p k : ℕ,2≤k →∀ cPar cChild : ℂ,
      cPar∈attractingPeriodLocus d p→cChild∈attractingPeriodLocus d (p*k) →
      ∀ (APar : HyperbolicMultiplierChart d p cPar) (AChild : HyperbolicMultiplierChart d (p*k) cChild),
      ∀ (FPar FChild : ℂ→ℂ),
      ContinuousOn FPar (closedBall (0:ℂ) 1) → EqOn FPar APar.ψ (ball 0 1) →
      ContinuousOn FChild (closedBall (0:ℂ) 1) → EqOn FChild AChild.ψ (ball 0 1) →
      ∀ ζ : ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→FChild 1=FPar ζ→
      ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) ∧ P 1=FChild 1 ∧
        EqOn (fun w : ℂ=>P (w^(d-1))) AChild.ψ
          (ball 1 (min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1))))∩ball 0 1) ∧
        InjOn P (closedBall 1 t) ∧
        (∀ w∈closedBall (1:ℂ) t,‖deriv P w‖≤M*‖deriv AChild.ψ 0‖) ∧
        (∀ w∈ball (0:ℂ) r,w.re<0→P (Complex.exp w)∈connectedComponentIn (hyperbolicLocus d) cChild) ∧
        (∀ w∈ball (0:ℂ) r,w≠0→B<(T w).im→P (Complex.exp w)∈connectedComponentIn (hyperbolicLocus d) cPar) :=
  UnboundedParentSide.actual_uniform_satellite_parameter_sides hd
    (UnboundedA2.actual_uniform_annular_noncriticality hd)

/-- Actual large-sibling closure lies in reciprocal log chart near the
correct marked real point k; this does not assert the full copy bound. -/
theorem actual_sibling_component_T_localization {d : ℕ} (hd : 2≤d) :
    ∃ K B R : ℝ,0<K ∧ 0<B ∧ 0<R ∧
      ∀ (p q k : ℕ),2≤q→2≤k→K<(k:ℝ)→
      ∀ (cPar cSibling : ℂ),
      cPar∈attractingPeriodLocus d (p*q)→cSibling∈attractingPeriodLocus d (p*q*k)→
      ∀ (APar : HyperbolicMultiplierChart d (p*q) cPar)
        (ASib : HyperbolicMultiplierChart d (p*q*k) cSibling),
      ∀ (FPar FSib : ℂ→ℂ),
      ContinuousOn FPar (closedBall (0:ℂ) 1)→EqOn FPar APar.ψ (ball 0 1)→
      ContinuousOn FSib (closedBall (0:ℂ) 1)→EqOn FSib ASib.ψ (ball 0 1)→
      ∀ z : ℂ,ExactPeriodicPoint d (FPar 1) z p→
        IsPrimitiveRoot (cycleMultiplier d (FPar 1) z p) q→
      ∀ ζ : ℂ,ζ=Complex.exp (2*(Real.pi:ℂ)*Complex.I/(((d-1:ℕ):ℂ)*(k:ℂ)))→
        ‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→FSib 1=FPar ζ→
      ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) ∧ P 1=FPar 1 ∧
        EqOn (fun w : ℂ=>P (w^(d-1))) APar.ψ
          (ball 1 (min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1))))∩ball 0 1) ∧
        (∀ a∈closure (connectedComponentIn (hyperbolicLocus d) cSibling),
          ∃ μ∈ball (1:ℂ) R,P μ=a ∧ Complex.log μ≠0 ∧ ‖T (Complex.log μ)-(k:ℂ)‖≤B) :=
  UnboundedSiblingTLocalization.actual_sibling_component_T_localization hd
    (UnboundedA2.actual_uniform_annular_noncriticality hd)

end GeneralMultibrot.UnboundedUniformCollarComplete
