/- Weight comparison on the literal analytic physical curve follows
from one-way class inclusion on the COMMON Banach slice. No
multiplicity assertion on an independently chosen scalar. -/
module
public import GeneralMultibrot.ActualPrimitiveBanachAnalyticOneWayDivision
public import Mathlib.Analysis.Analytic.Order
@[expose] public section
noncomputable section
open Set Filter Topology Complex
open GeneralMultibrot.ActualPrimitiveBanachAnalyticOneWayDivision
namespace GeneralMultibrot.ActualPrimitiveMovingScalarCanonicalWeight
set_option autoImplicit false

theorem actual_moving_scalar_canonical_weight
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
    {c:ℂ}{q:ℂ→E}(hq:AnalyticAt ℂ q c)
    {F G:E→ℂ}(hF:AnalyticAt ℂ F (q c))(hG:AnalyticAt ℂ G (q c))
    (hF0:F (q c)=0)(hDF:fderiv ℂ F (q c)≠0)(hDG:fderiv ℂ G (q c)≠0)
    (hClass:∀ᶠ x in 𝓝 (q c),F x=0→G x=0):
    analyticOrderAt (G∘q) c=analyticOrderAt (F∘q) c:=by
  obtain ⟨U,hU,hUn,hEq⟩:=actual_banach_analytic_one_way_unit
    hF hG hF0 hDF hDG hClass
  have hUa:AnalyticAt ℂ (U∘q) c:=hU.comp hq
  have hFa:AnalyticAt ℂ (F∘q) c:=hF.comp hq
  have hUn':(U∘q) c≠0:=hUn
  have he:(G∘q)=ᶠ[𝓝 c] (U∘q)*(F∘q):=
    hq.continuousAt.tendsto.eventually hEq
  rw[analyticOrderAt_congr he,analyticOrderAt_mul hUa hFa,
    hUa.analyticOrderAt_eq_zero.2 hUn',zero_add]
end GeneralMultibrot.ActualPrimitiveMovingScalarCanonicalWeight
