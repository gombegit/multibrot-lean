/- Two analytic scalar functions related by real analytic units to one
literal third scalar have an analytic unit on the WHOLE common Banach
germ. No division at a zero of the scalar occurs. SOURCE ONLY. -/
module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Complex
namespace GeneralMultibrot.ActualPrimitiveCommonAnalyticUnitsTrans
set_option autoImplicit false
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

theorem actual_common_analytic_unit_trans
    {p:E}{F G T:E→ℂ}
    (hF:∃u:E→ℂ,AnalyticAt ℂ u p∧u p≠0∧∀ᶠ x in 𝓝 p,T x=u x*F x)
    (hG:∃v:E→ℂ,AnalyticAt ℂ v p∧v p≠0∧∀ᶠ x in 𝓝 p,T x=v x*G x):
    ∃w:E→ℂ,AnalyticAt ℂ w p∧w p≠0∧∀ᶠ x in 𝓝 p,G x=w x*F x:=by
  obtain ⟨u,hu,hu0,huEq⟩:=hF
  obtain ⟨v,hv,hv0,hvEq⟩:=hG
  let w:=fun x=>u x/v x
  refine ⟨w,hu.div hv hv0,div_ne_zero hu0 hv0,?_⟩
  filter_upwards[huEq,hvEq,hv.continuousAt.eventually_ne hv0] with x hx hy hvx
  have he:u x*F x=v x*G x:=hx.symm.trans hy
  dsimp[w]
  apply (mul_left_cancel₀ hvx)
  calc v x*G x=u x*F x:=he.symm
    _=v x*(u x/v x*F x):=by field_simp [hvx] <;> ring
end GeneralMultibrot.ActualPrimitiveCommonAnalyticUnitsTrans
