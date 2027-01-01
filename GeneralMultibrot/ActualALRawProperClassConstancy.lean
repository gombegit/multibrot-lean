/- Exact local proper homotopy of a raw ordinal gap preserves source
PTriv and every projected marked Arc test. No assumed continuity of
class map, and no marked representatives with an adjustable deck. -/
module
public import GeneralMultibrot.ActualPrimitiveProjectedNontrivial
public import GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift
public import GeneralMultibrot.ActualPrimitiveCompactTrivialReflection
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.RouteArcCount GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift
open GeneralMultibrot.ActualPrimitiveCompactTrivialReflection
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitiveProjectedNontrivial
namespace GeneralMultibrot.ActualALRawProperClassConstancy
local notation "J₀"=> ((Ioo (0:ℝ) 1) : Type _)
theorem actual_raw_propclass_constant {X:Set ℂ}{a b:J₀→X}(h:PHom a b):
    PTriv a↔PTriv b:=
  ⟨ptriv_congr (phom_symm h),ptriv_congr h⟩

theorem actual_raw_markedclass_constant {X:Set ℂ}{p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    {Q:Option (Fin p)→ℂ→ℂ}{k:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) Q k)(L:LowSystem H)
    (C:PhysicalHoles U K)(Ex:EndExhaustion (U:=U) (K:=K) Q k)
    (q:X→physicalDomain U K)(hq:IsProperMap q)
    (α:Arc Q k){a b:J₀→X}(h:PHom a b):
    (∃A:MarkedPath (Y:=physicalDomain U K) α,A.path=q∘a)↔
      (∃B:MarkedPath (Y:=physicalDomain U K) α,B.path=q∘b):=by
  have hAB:PHom (q∘a) (q∘b):=proper_map_phom hq h
  constructor
  · rintro ⟨A,hA⟩
    exact actual_marked_path_in_class H L C Ex C.openDomain α A _ (hA.symm ▸ hAB)
  · rintro ⟨B,hB⟩
    exact actual_marked_path_in_class H L C Ex C.openDomain α B _ (hB.symm ▸ phom_symm hAB)
end GeneralMultibrot.ActualALRawProperClassConstancy
