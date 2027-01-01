/- Literal actual set equality with physically equal trim and mark homeomorphisms supplied by the same true frame. -/
module
public import GeneralMultibrot.ActualPrimitiveRawRekey
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveRawRekey
namespace GeneralMultibrot.ActualPrimitiveRawRekeyAs
set_option maxHeartbeats 2200000
variable {K K' X:Set ℂ}{η:Type*}(O:ℂ≃ₜℂ)(he:K=K')
variable (T:↥(Y O (K:=K))≃ₜX)(E:η→ℂ≃ₜℂ)(B:η→ℝ)(M:↥(Kᶜ)≃ₜext E)(hX:X⊆Y O (K:=K))
variable {R:ℝ}{i j:η}{A₀ A₁:ℂ≃ₜℂ}{r₀ r₁:ℝ}
variable (u:RawData O R T E B M hX i j A₀ A₁ r₀ r₁)
variable (T':↥(Y O (K:=K'))≃ₜX)(M':↥(K'ᶜ)≃ₜext E)(hX':X⊆Y O (K:=K'))
variable (hT:T'=rekeyTrim O he T)(hM:M'=rekeyMark he E M)
def rekeyRawAs:RawData O R T' E B M' hX' i j A₀ A₁ r₀ r₁:=by
  subst T';subst M';exact rekeyRaw O he T E B M hX u
@[simp] theorem actual_rekeyAs_raw:(rekeyRawAs O he T E B M hX u T' M' hX' hT hM).raw=u.raw:=by
  subst T';subst M';exact actual_rekey_raw O he T E B M hX u
@[simp] theorem actual_rekeyAs_path:(rekeyRawAs O he T E B M hX u T' M' hX' hT hM).path=u.path:=by
  subst T';subst M';exact actual_rekey_path O he T E B M hX u
theorem actual_rekeyAs_chosen_mark:
    markPath O E M' (rekeyRawAs O he T E B M hX u T' M' hX' hT hM).chosen.path=markPath O E M u.chosen.path:=by
  subst T';subst M';exact actual_rekey_chosen_mark O he T E B M hX u
theorem actual_rekeyAs_canonical_value(z:J):
    ((rekeyRawAs O he T E B M hX u T' M' hX' hT hM).canonical.path z:ℂ)=u.canonical.path z:=by
  subst T';subst M';exact actual_rekey_canonical_value O he T E B M hX u z
end GeneralMultibrot.ActualPrimitiveRawRekeyAs
#print axioms GeneralMultibrot.ActualPrimitiveRawRekeyAs.actual_rekeyAs_chosen_mark
