/- Local original physical parameter fields constructed independently
on two old charts are literally restrictions of the common field:
their normalized polynomial is identical on the measured closures.
This is not a comparison of separately chosen analytic germs. -/
module
public import GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
public import GeneralMultibrot.ActualPrimitiveCommonPhysicalTanLimit
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
namespace GeneralMultibrot.ActualPrimitivePhysicalTanRestrictionIdentity
set_option autoImplicit false

theorem actual_tan_eq_of_same_physical_return
    {d:ℕ}{X:Set ℂ}{q p:Tan d X}{G:ℂ→ℂ}
    (hq:EqOn (fn q) G (closure X))(hp:EqOn (fn p) G (closure X)):q=p:=by
  apply Subtype.ext
  ext z
  have he:(fn q) z=(fn p) z:=(hq z.2).trans (hp z.2).symm
  rw[fn_of q z.2,fn_of p z.2] at he
  exact add_right_cancel he

theorem actual_physical_tan_restriction_identity
    {d:ℕ}{X V:Set ℂ}(hVX:V⊆X)
    {c:ℂ}{q:ℂ→Tan d X}{p:ℂ→Tan d V}{G:ℂ→ℂ→ℂ}
    (hq:∀ᶠ z in 𝓝 c,EqOn (fn (q z)) (G z) (closure X))
    (hp:∀ᶠ z in 𝓝 c,EqOn (fn (p z)) (G z) (closure V)):
    (fun z=>tanRestrict hVX (q z))=ᶠ[𝓝 c] p:=by
  filter_upwards[hq,hp] with z hz hpz
  exact actual_tan_eq_of_same_physical_return
    (fun w hw=>(fn_tanRestrict_eq hVX (q z) hw).trans (hz (closure_mono hVX hw))) hpz
end GeneralMultibrot.ActualPrimitivePhysicalTanRestrictionIdentity
