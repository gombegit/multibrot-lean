/- Both directions of peripheral triviality for the actual raw
positive-contour crossing and its fixed compact center representative.
The same true trim/canonical attachment and proper physical marking
are used; neither correspondence of classes nor triviality is guessed. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundedFullTrivialPush
public import GeneralMultibrot.ActualPrimitiveCompactTrivialEquivalence
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveCompactTrivialReflection
open GeneralMultibrot.ActualPrimitiveCompactTrivialEquivalence
open GeneralMultibrot.ActualPrimitiveBoundedFullTrivialPush
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery
open GeneralMultibrot.ActualPrimitiveTrimClassReflection
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass (phom_map_homeo)
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
namespace GeneralMultibrot.ActualPrimitiveRawTrivialEquivalence
set_option maxHeartbeats 2800000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)
variable {K X:Set ℂ}(O:ℂ≃ₜℂ)(r:ℝ)(hr:0<r)(hr₁:r<1)(hCore:K⊆O ''ball 0 r)
variable (T:↥(Y O (K:=K))≃ₜX)(B:ι→ℝ)(M:↥(Kᶜ)≃ₜext E)(hX:X⊆Y O (K:=K))
variable (hB:∀i,1<B i)(hDis:Pairwise (Disjoint on broad E B))
variable {i j:ι}{A₀ A₁:ℂ≃ₜℂ}{r₀ r₁:ℝ}
variable (u:RawData O r T E B M hX i j A₀ A₁ r₀ r₁)
variable (a:C(I₀,ℂ))(ha:Proper (⋃i,disk E i) a)
variable (hComp:PHom (markPath O E M u.canonical.path) (actualGap E a ha))
include hr hr₁ hCore hB hDis hComp in
theorem actual_raw_trivial_iff_compact:
    PTriv u.path↔Trivial (⋃i,disk E i) a:=by
  refine ⟨?_,actual_compact_trivial_forces_raw_trivial E O r hr hr₁ hCore T B M hX u a ha hComp⟩
  intro hT
  have hTc:PTriv (T∘u.canonical.path):=ptriv_congr u.trimClass hT
  have hP:=ptriv_push T.symm hTc
  have he:T.symm∘(T∘u.canonical.path)=u.canonical.path:=by funext t;exact T.symm_apply_apply _
  rw[he] at hP
  have hF:=actual_bounded_full_trivial_push O r hr hr₁ hCore u.canonical.path u.canonical.rangeSmall hP
  have hM:PTriv (markPath O E M u.canonical.path):=ptriv_push M hF
  exact actual_ptriv_compact_trivial E B hB hDis a ha (ptriv_congr (phom_symm hComp) hM)
end GeneralMultibrot.ActualPrimitiveRawTrivialEquivalence
#print axioms GeneralMultibrot.ActualPrimitiveRawTrivialEquivalence.actual_raw_trivial_iff_compact
