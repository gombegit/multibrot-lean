/-
The exact partial biholomorphism used to define the Sard exceptional
set in the actual contact registry has analytic inverse on its own
target. Projection of a C¹ lifted contour therefore has its strict
real derivative at every actual chart contact.
-/
module
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Biholomorph
public import GeneralMultibrot.ActualALAnalyticContourStrict
import Mathlib.Analysis.Complex.CauchyIntegral
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualALAnalyticContourStrict
namespace GeneralMultibrot.ActualALInverseChartProjectionStrict
set_option maxHeartbeats 800000
set_option Elab.async false

theorem actual_inverse_chart_projection_strict {O:Set ℂ}{q:ℂ→ℂ}
    (hO:IsOpen O)(hq:DifferentiableOn ℂ q O)(hi:InjOn q O)
    (Γ:ℝ→ℂ)(u:ℝ)(hΓ:ContDiffAt ℝ 1 Γ u)(hContact:Γ u∈q '' O):
    let E:=DifferentiableOn.toOpenPartialHomeomorph hq hO hi
    HasStrictDerivAt (fun v:ℝ=>(E.symm (Γ v)).re)
      (deriv (fun v:ℝ=>(E.symm (Γ v)).re) u) u:=by
  let E:=DifferentiableOn.toOpenPartialHomeomorph hq hO hi
  have hT:E.target=q '' O:=by simp [E]
  have hInv:DifferentiableOn ℂ E.symm E.target:=by
    rw [hT]
    exact DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm hq hO hi
  have hMem:Γ u∈E.target:=hT.symm ▸ hContact
  have hAnalytic:AnalyticAt ℂ E.symm (Γ u):=hInv.analyticOnNhd E.open_target _ hMem
  exact actual_analytic_chart_contour_projection_strict E.symm Γ u hAnalytic hΓ

end GeneralMultibrot.ActualALInverseChartProjectionStrict
