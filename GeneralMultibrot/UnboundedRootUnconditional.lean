/-
Private GeneralMultibrot research development.
Unconditional actual uniform near-one root chart consequences of
the completely verified general-degree A.2/A.3 and classical
punctured-plane geometry. This is local multiplier-one extension;
no off-one annular estimate is claimed.
-/
module
public import GeneralMultibrot.UnboundedA3Assembly
public import GeneralMultibrot.UnboundedSatelliteUniformDistortion
public import GeneralMultibrot.UnboundedRamifiedChart
public import GeneralMultibrot.UnboundedPuncturedHalfplaneArea

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedRootUnconditional
open Set Filter Topology Complex Function Metric
open scoped Real
open GeneralMultibrot.UnboundedMarkedMultiplierCover
open GeneralMultibrot.UnboundedFiniteOrbitArea (CuspUniformization GaussBonnet)
set_option maxHeartbeats 2000000

theorem actual_near_one_marked_noncritical {d : ℕ} (hd : 2≤d) :
    ∃ R : ℝ,0<R ∧ ∀ n : ℕ,0<n →
      ∀ v∈exactMarkedLocus d n (ball (1:ℂ) R\{1}),∀ γ : ℂ→ℂ,γ v.1=v.2→AnalyticAt ℂ γ v.1 →
      (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0 := by
  obtain ⟨η,hη,_,h⟩ := GeneralMultibrot.UnboundedA2.actual_uniform_near_one_branch_deriv hd
  refine ⟨η,hη,?_⟩
  intro n hn v hv γ hγ0 hγ hfix
  have hv' : ExactPeriodicPoint d v.1 v.2 n ∧ cycleMultiplier d v.1 v.2 n∈ball (1:ℂ) η\{1} := hv
  exact h n v.1 v.2 hv'.1 hv'.2.2 (mem_ball_iff_norm.1 hv'.2.1) γ hγ0 hγ hfix

theorem actual_uniform_satellite_root_chart {d : ℕ} (hd : 2≤d) :
    ∃ R l M t : ℝ,0<R ∧ 0<l ∧ 0<M ∧ 0<t ∧ t≤R/8 ∧
      ∀ p q : ℕ,2≤q → ∀ c0 z : ℂ,ExactPeriodicPoint d c0 z p →
      IsPrimitiveRoot (cycleMultiplier d c0 z p) q →
      ∀ c : ℂ,c∈attractingPeriodLocus d (p*q) → ∀ A : HyperbolicMultiplierChart d (p*q) c,
      ∀ F : ℂ→ℂ, ContinuousOn F (closedBall (0:ℂ) 1) → EqOn F A.ψ (ball 0 1) →
      F 1=c0 →
      ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) ∧ P 1=c0 ∧
        EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ
          (ball 1 (min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1))))∩ball 0 1) ∧
        (∀ μ∈ball (1:ℂ) R, μ≠1→∃ z' : ℂ,ExactPeriodicPoint d (P μ) z' (p*q) ∧ cycleMultiplier d (P μ) z' (p*q)=μ) ∧
        (∀ μ : ℂ,‖μ-1‖≤R/8→l*‖deriv A.ψ 0‖≤‖deriv P μ‖ ∧ ‖deriv P μ‖≤M*‖deriv A.ψ 0‖) ∧
        (∀ x∈closedBall (1:ℂ) t,∀ y∈closedBall (1:ℂ) t,
          l/2*‖deriv A.ψ 0‖*‖x-y‖≤‖P x-P y‖ ∧ ‖P x-P y‖≤M*‖deriv A.ψ 0‖*‖x-y‖) ∧
        InjOn P (closedBall (1:ℂ) t) :=
  GeneralMultibrot.UnboundedSatelliteUniformDistortion.actual_uniform_satellite_root_chart
    GeneralMultibrot.UnboundedPunctureCharts.actual_cuspUniformization
    GeneralMultibrot.UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hd
    (actual_near_one_marked_noncritical hd)

theorem actual_uniform_genuine_root_chart {d : ℕ} (hd : 2≤d) :
    ∃ R l C : ℝ,0<R ∧ 0<l ∧ 0<C ∧
      ∀ n : ℕ,∀ c : ℂ,c∈attractingPeriodLocus d n→∀ A : HyperbolicMultiplierChart d n c,
      ∀ F : ℂ→ℂ,ContinuousOn F (closedBall (0:ℂ) 1)→ EqOn F A.ψ (ball 0 1)→
      ∀ ζ : ℂ,‖ζ‖=1→ζ^(d-1)=1→
      ∀ z : ℂ,ExactPeriodicPoint d (F ζ) z n→cycleMultiplier d (F ζ) z n=1→
      ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) ∧ P 1=F ζ ∧
        EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ
          (ball ζ (min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1))))∩ball 0 1) ∧
        (∀ μ∈ball (1:ℂ) R, μ≠1→∃ z' : ℂ,ExactPeriodicPoint d (P μ) z' n ∧ cycleMultiplier d (P μ) z' n=μ) ∧
        analyticOrderAt (fun μ=>P μ-P 1) 1=2 ∧
        (∀ μ : ℂ,‖μ-1‖≤R/16→
          l*‖deriv A.ψ 0‖*‖μ-1‖≤‖deriv P μ‖ ∧ ‖deriv P μ‖≤C*‖deriv A.ψ 0‖*‖μ-1‖) :=
  GeneralMultibrot.UnboundedRamifiedChart.actual_uniform_genuine_root_chart
    GeneralMultibrot.UnboundedPunctureCharts.actual_cuspUniformization
    GeneralMultibrot.UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hd
    (actual_near_one_marked_noncritical hd)

theorem actual_uniform_neutral_bounded_extension {d : ℕ} (hd : 2≤d) :
    ∃ R r K : ℝ,0<R ∧ 0<r ∧ 0<K ∧
      ∀ n : ℕ,∀ c : ℂ,c∈attractingPeriodLocus d n →
      ∀ A : HyperbolicMultiplierChart d n c,∃ F : ℂ→ℂ,
        ContinuousOn F (closedBall (0:ℂ) 1) ∧ EqOn F A.ψ (ball (0:ℂ) 1) ∧
        ∀ ζ : ℂ,‖ζ‖=1→ζ^(d-1)=1→∃ P : ℂ→ℂ,
        AnalyticOnNhd ℂ P (ball 1 R) ∧ P 1=F ζ ∧
        EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ (ball ζ r∩ball 0 1) ∧
        ∀ μ : ℂ,‖μ-1‖≤R/2→‖P μ-A.ψ 0‖≤‖deriv A.ψ 0‖*K :=
  GeneralMultibrot.UnboundedFiniteOrbitArea.actual_uniform_neutral_bounded_extension
    GeneralMultibrot.UnboundedPunctureCharts.actual_cuspUniformization
    GeneralMultibrot.UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hd
    (actual_near_one_marked_noncritical hd)

end GeneralMultibrot.UnboundedRootUnconditional
