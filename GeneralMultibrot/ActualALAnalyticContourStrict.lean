/-
Regular holomorphic pullbacks of actual horizontal annular contours are
C¹ as real parameter maps. Inverse chart projection preserves C¹, so
at a noncritical real level the derivative is strict. This is the
analytic input needed for the finite regular-contact branch atlas.
-/
module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
namespace GeneralMultibrot.ActualALAnalyticContourStrict
set_option maxHeartbeats 1000000
set_option Elab.async false

/-- An actual continuous lift of a horizontal analytic contour by a
noncritical holomorphic map agrees locally with its analytic inverse. -/
theorem actual_lifted_analytic_contour_contDiffAt
    (G P:ℂ→ℂ)(q:ℝ→ℂ)(r u:ℝ)
    (hG:AnalyticAt ℂ G (q u))(hReg:deriv G (q u)≠0)
    (hP:AnalyticAt ℂ P ((u:ℂ)+(r:ℂ)*I))(hq:ContinuousAt q u)
    (hEq:∀v:ℝ,G (q v)=P ((v:ℂ)+(r:ℂ)*I)):
    ContDiffAt ℝ 1 q u:=by
  let C:ℝ→ℂ:=fun v=>P ((v:ℂ)+(r:ℂ)*I)
  let T:ℂ→ℂ:=hG.hasStrictDerivAt.localInverse G _ _ hReg
  have hPc:ContDiffAt ℂ 1 P ((u:ℂ)+(r:ℂ)*I):=hP.contDiffAt
  have hPr:ContDiffAt ℝ 1 P ((u:ℂ)+(r:ℂ)*I):=hPc.restrict_scalars ℝ
  have hAffine:ContDiffAt ℝ 1 (fun v:ℝ=>(v:ℂ)+(r:ℂ)*I) u:=by
    exact (Complex.ofRealCLM.contDiff.contDiffAt).add contDiffAt_const
  have hCc:ContDiffAt ℝ 1 C u:=hPr.comp u hAffine
  have hTa:AnalyticAt ℂ T (G (q u)):=hG.analyticAt_localInverse hReg
  have hTc:ContDiffAt ℂ 1 T (G (q u)):=hTa.contDiffAt
  have hTr:ContDiffAt ℝ 1 T (C u):=by
    change ContDiffAt ℝ 1 T (P ((u:ℂ)+(r:ℂ)*I))
    rw [←hEq u]
    exact hTc.restrict_scalars ℝ
  have hInv:∀ᶠ w in 𝓝 (q u),T (G w)=w:=hG.hasStrictDerivAt.eventually_left_inverse hReg
  have hLocal:∀ᶠ v in 𝓝 u,T (G (q v))=q v:=hq.eventually hInv
  have hSame:q=ᶠ[𝓝 u] T∘C:=by
    filter_upwards [hLocal] with v hv
    change q v=T (P ((v:ℂ)+(r:ℂ)*I))
    rw [←hEq v]
    exact hv.symm
  exact (hTr.comp u hCc).congr_of_eventuallyEq hSame

/-- In the actual inverse analytic coordinate the lifted contour is
C¹ in its real parameter. Therefore a regular real projection level
has the strict derivative required by the local inverse atlas. -/
theorem actual_analytic_chart_contour_projection_strict
    (L:ℂ→ℂ)(q:ℝ→ℂ)(u:ℝ)
    (hL:AnalyticAt ℂ L (q u))(hq:ContDiffAt ℝ 1 q u):
    HasStrictDerivAt (fun t:ℝ=>(L (q t)).re)
      (deriv (fun t:ℝ=>(L (q t)).re) u) u:=by
  have hLc:ContDiffAt ℂ 1 L (q u):=hL.contDiffAt
  have hLr:ContDiffAt ℝ 1 L (q u):=hLc.restrict_scalars ℝ
  have hComp:ContDiffAt ℝ 1 (L∘q) u:=hLr.comp u hq
  have hRe:ContDiffAt ℝ 1 (fun z:ℂ=>z.re) (L (q u)):=Complex.reCLM.contDiff.contDiffAt
  have hF:ContDiffAt ℝ 1 (fun t:ℝ=>(L (q t)).re) u:=hRe.comp u hComp
  exact hF.hasStrictDerivAt_deriv (by norm_num)

end GeneralMultibrot.ActualALAnalyticContourStrict
