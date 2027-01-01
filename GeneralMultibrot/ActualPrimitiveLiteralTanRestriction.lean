/- Literal continuous-linear restriction of the normalized unicritical
Tan slice to a smaller physical domain. Its coefficients and fn
evaluation are unchanged on the smaller closure. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveBanachSlice
public import GeneralMultibrot.ActualPrimitiveGermRestrictionInjective
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
@[expose] public section
noncomputable section
open Set Topology
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveGermRestrictionInjective
namespace GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
set_option autoImplicit false
set_option maxHeartbeats 1200000

def closureInclusion {U V:Set ℂ}(hVU:V⊆U):C(closure V,closure U):=
  ⟨fun z=>⟨z,closure_mono hVU z.2⟩,continuous_subtype_val.subtype_mk _⟩

def tanRestrict {d:ℕ}{U V:Set ℂ}(hVU:V⊆U):Tan d U→L[ℂ]Tan d V:=
  let L:Tan d U→L[ℂ](BoundedContinuousFunction (closure V) ℂ):=
    (BoundedContinuousFunction.compContinuousCLM ℂ ℂ (closureInclusion hVU)).comp
      (Tan d U).subtypeL
  L.codRestrict (Tan d V) (by
    intro q
    obtain ⟨F,hF,hQ,hOrd⟩:=q.2
    refine ⟨F,hF.mono hVU,?_,hOrd⟩
    intro z
    exact hQ ⟨z,closure_mono hVU z.2⟩)

theorem tanRestrict_apply {d:ℕ}{U V:Set ℂ}(hVU:V⊆U)(q:Tan d U)(z:closure V):
    (tanRestrict hVU q).1 z=q.1 ⟨z,closure_mono hVU z.2⟩:=rfl

theorem fn_tanRestrict_eq {d:ℕ}{U V:Set ℂ}(hVU:V⊆U)(q:Tan d U):
    EqOn (fn (tanRestrict hVU q)) (fn q) (closure V):=by
  intro z hz
  rw[fn_of _ hz,fn_of _ (closure_mono hVU hz),tanRestrict_apply]

theorem tanRestrict_injective {d:ℕ}{U V:Set ℂ}(hU:IsOpen U)(hUc:IsPreconnected U)
    (hV:IsOpen V)(hVne:V.Nonempty)(hVU:V⊆U):
    Function.Injective (tanRestrict (d:=d) hVU):=
  actual_tan_germ_restriction_injective hU hUc hV hVne hVU
    (tanRestrict hVU) (tanRestrict_apply hVU)

theorem tanRestrict_comp {d:ℕ}{U V W:Set ℂ}(hWU:W⊆V)(hVU:V⊆U):
    (tanRestrict (d:=d) hWU).comp (tanRestrict hVU)=tanRestrict (hWU.trans hVU):=by
  ext q z
  rfl
end GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
