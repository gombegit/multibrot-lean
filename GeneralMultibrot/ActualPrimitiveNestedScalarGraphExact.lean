/- Abstract scalar graph closure using compatible nested projectors.
No actual external-class projector is asserted here. The scalar graph is
independently given (e.g. actual_analytic_scalar_contraction_graph), and
the smaller residual chord and rank-one derivative must be genuine. -/
module
public import GeneralMultibrot.ActualPrimitiveAnalyticChordNonzero
public import Mathlib.Analysis.Analytic.Uniqueness
import GeneralMultibrot.ActualPrimitiveNestedScalarGraphRestrictedChord
import GeneralMultibrot.ActualPrimitiveNontrivialResidualAnalyticLine
import Mathlib.Analysis.Normed.Module.Completion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPrimitiveNestedScalarGraphExact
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
theorem actual_nested_scalar_residual_graph
    {p:F}{a:ℝ}(ha:0<a)
    (U V:E→F)(R:F→G)(ν:F→L[ℂ]G)(hν:Injective ν)
    (α:F→L[ℂ]ℂ)(w:G)
    (hR:AnalyticAt ℂ R p)
    (hRank:fderiv ℂ R p=α.smulRight w)
    (hUp:U 0=p)(hVp:V 0=p)
    (hU:AnalyticOnNhd ℂ U (ball (0:E) a))
    (hV:AnalyticOnNhd ℂ V (ball (0:E) a))
    (hSc:∀x∈ball (0:E) a,α (U x-V x)=0)
    (hComp:∀ᶠ x in 𝓝 (0:E),R (U x)-R (V x)=ν (U x-V x)):
    ∀x∈ball (0:E) a,U x=V x:=by
  have hKer : ∀ᶠ x in 𝓝 (0 : E), fderiv ℂ R p (U x - V x) = 0 := by
    filter_upwards [ball_mem_nhds (0 : E) ha] with x hx
    rw [hRank, ContinuousLinearMap.smulRight_apply, hSc x hx, zero_smul]
  exact GeneralMultibrot.ActualPrimitiveNestedScalarGraphRestrictedChord.actual_nested_scalar_residual_graph_restricted_chord
    ha U V R ν hν hR hKer hUp hVp hU hV hComp

/-- A germ version of the chord criterion. Only the auxiliary map used to select
a line takes values in the completion, so no completeness assumption on F is needed. -/
theorem actual_nested_scalar_residual_germ
    {p : F} (U V : E → F) (R : F → G) (ν : F →L[ℂ] G) (hν : Injective ν)
    (hR : AnalyticAt ℂ R p)
    (hKer : ∀ᶠ x in 𝓝 (0 : E), fderiv ℂ R p (U x - V x) = 0)
    (hUp : U 0 = p) (hVp : V 0 = p)
    (hU : AnalyticAt ℂ U 0) (hV : AnalyticAt ℂ V 0)
    (hComp : ∀ᶠ x in 𝓝 (0 : E), R (U x) - R (V x) = ν (U x - V x)) :
    ∀ᶠ x in 𝓝 (0 : E), U x = V x := by
  by_contra hN
  let B : E → F := fun x => U x - V x
  have hB : AnalyticAt ℂ B 0 := hU.sub hV
  let ι : F →ₗᵢ[ℂ] UniformSpace.Completion F := UniformSpace.Completion.toComplₗᵢ
  have hBA : AnalyticAt ℂ (ι.toContinuousLinearMap ∘ B) 0 :=
    (ι.toContinuousLinearMap.analyticAt _).comp hB
  have hBN : ¬∀ᶠ x in 𝓝 (0 : E), (ι.toContinuousLinearMap ∘ B) x = 0 := by
    intro h
    apply hN
    filter_upwards [h] with x hx
    exact sub_eq_zero.mp (ι.injective (hx.trans (map_zero ι).symm))
  obtain ⟨v, _, hv⟩ :=
    GeneralMultibrot.ActualPrimitiveNontrivialResidualAnalyticLine.actual_analytic_nontrivial_germ_has_line
      hBA hBN
  let l : ℂ → E := fun t => 0 + t • v
  have hl : AnalyticAt ℂ l 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hl0 : l 0 = 0 := by simp [l]
  have ht : Tendsto l (𝓝 0) (𝓝 0) := by rw [← hl0]; exact hl.continuousAt.tendsto
  have hUL : Tendsto (U ∘ l) (𝓝 0) (𝓝 p) := by rw [← hUp]; exact hU.continuousAt.tendsto.comp ht
  have hVL : Tendsto (V ∘ l) (𝓝 0) (𝓝 p) := by rw [← hVp]; exact hV.continuousAt.tendsto.comp ht
  have hCurve : AnalyticAt ℂ (fun t => U (l t) - V (l t)) 0 := hB.comp_of_eq hl hl0
  have hNon : ¬∀ᶠ t : ℂ in 𝓝 0, U (l t) - V (l t) = 0 := by
    intro h
    apply hv
    filter_upwards [h] with t ht
    change ι.toContinuousLinearMap (U (l t) - V (l t)) = 0
    rw [ht, map_zero]
  let L := fderiv ℂ R p
  let R₀ : F → G := fun z => R z - L z
  have hR₀ : AnalyticAt ℂ R₀ p := hR.sub (L.analyticAt p)
  have hd : HasFDerivAt R₀ (L - L) p :=
    hR.differentiableAt.hasFDerivAt.sub L.hasFDerivAt
  have hChord : ∀ᶠ t : ℂ in 𝓝 0,
      R₀ (U (l t)) - R₀ (V (l t)) = ν (U (l t) - V (l t)) := by
    filter_upwards [ht.eventually hComp, ht.eventually hKer] with t he hk
    change L (U (l t) - V (l t)) = 0 at hk
    rw [map_sub] at hk
    unfold R₀
    rw [sub_sub_sub_comm, he, hk, sub_zero]
  exact (actual_analytic_chord_derivative_nonzero ν hν hR₀ hUL hVL hCurve hNon hChord)
    (hd.fderiv.trans (sub_self L))

end GeneralMultibrot.ActualPrimitiveNestedScalarGraphExact
