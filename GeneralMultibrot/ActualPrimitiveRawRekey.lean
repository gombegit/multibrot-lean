/- Exact same raw data under an equality of the original compact core
sets. Homeomorphisms are transported with the literal set congruence;
physical raw curve, raw class, and marked chosen/canonical paths do
not change. This connects the actual union of compact component
labels to the literal iterate Preimage core in the same PartTower. -/
module
public import GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
namespace GeneralMultibrot.ActualPrimitiveRawRekey
set_option maxHeartbeats 2200000
variable {K K' X:Set ℂ}{η:Type*}(O:ℂ≃ₜℂ)(he:K=K')
def rekeyY:↥(Y O (K:=K'))≃ₜ↥(Y O (K:=K)):=Homeomorph.setCongr (congrArg (fun S=>Y O (K:=S)) he.symm)
def rekeyExterior:↥(K'ᶜ)≃ₜ↥(Kᶜ):=Homeomorph.setCongr (congrArg compl he.symm)
variable (T:↥(Y O (K:=K))≃ₜX)(E:η→ℂ≃ₜℂ)(B:η→ℝ)(M:↥(Kᶜ)≃ₜext E)(hX:X⊆Y O (K:=K))
def rekeyTrim:↥(Y O (K:=K'))≃ₜX:=(rekeyY O he).trans T
def rekeyMark:↥(K'ᶜ)≃ₜext E:=(rekeyExterior he).trans M
def rekeySub:X⊆Y O (K:=K'):=hX.trans (congrArg (fun S=>Y O (K:=S)) he).subset
variable {R:ℝ}{i j:η}{A₀ A₁:ℂ≃ₜℂ}{r₀ r₁:ℝ}
variable (u:RawData O R T E B M hX i j A₀ A₁ r₀ r₁)
def rekeyRaw:RawData O R (rekeyTrim O he T) E B (rekeyMark he E M) (rekeySub O he hX) i j A₀ A₁ r₀ r₁:=by
  subst K'
  exact u
@[simp] theorem actual_rekey_raw:
    (rekeyRaw O he T E B M hX u).raw=u.raw:=by subst K';rfl
@[simp] theorem actual_rekey_path:
    (rekeyRaw O he T E B M hX u).path=u.path:=by subst K';rfl
theorem actual_rekey_chosen_mark:
    markPath O E (rekeyMark he E M) (rekeyRaw O he T E B M hX u).chosen.path=markPath O E M u.chosen.path:=by
  subst K';rfl
theorem actual_rekey_canonical_value(z:J):
    ((rekeyRaw O he T E B M hX u).canonical.path z:ℂ)=(u.canonical.path z:ℂ):=by subst K';rfl
end GeneralMultibrot.ActualPrimitiveRawRekey
#print axioms GeneralMultibrot.ActualPrimitiveRawRekey.actual_rekey_chosen_mark
#print axioms GeneralMultibrot.ActualPrimitiveRawRekey.actual_rekey_canonical_value
