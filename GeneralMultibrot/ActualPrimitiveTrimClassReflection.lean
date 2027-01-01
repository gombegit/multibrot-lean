/- Actual reflected proper-class assembly. The canonical radial raw
attachment supplies the true trim class, and the chosen marked
attachment is compared in the same full physical exterior by the
checked finite raw-middle class. Bounded reflection then returns
that class to the true source trim. No assumption that inclusion
between different punctured domains is proper. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundedClassRecovery
public import GeneralMultibrot.ActualPrimitiveDetouredTowerClass
public import GeneralMultibrot.ActualPrimitivePHomJoinRecovery
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass (phom_map_homeo)
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery
namespace GeneralMultibrot.ActualPrimitiveTrimClassReflection
set_option maxHeartbeats 3500000
variable {K X: Set ℂ}(A:ℂ≃ₜℂ)(r:ℝ)(hr:0<r)(hr₁:r<1)
variable (hCore:K⊆A ''ball 0 r)
variable (T:↥(Y A (K:=K))≃ₜX)
def fullIncl(z:Y A (K:=K)):↥(Kᶜ):=⟨z,z.property.2⟩
variable (a b:J→Y A (K:=K))
variable (ha:∀t:J,‖A.symm (a t:ℂ)‖<r)(hb:∀t:J,‖A.symm (b t:ℂ)‖<r)
include hr hr₁ hCore ha hb in
theorem actual_trim_class_reflect (hFull:PHom (fullIncl A∘a) (fullIncl A∘b)):
    PHom (T∘a) (T∘b):=by
  have h:=actual_bounded_class_reflection A r hr hCore hr₁ (fullIncl A∘a) (fullIncl A∘b) hFull ha hb
  have hA:inY A r hr₁ (fullIncl A∘a) ha=a:=by funext t;apply Subtype.ext;rfl
  have hB:inY A r hr₁ (fullIncl A∘b) hb=b:=by funext t;apply Subtype.ext;rfl
  rw [hA,hB] at h
  exact phom_map_homeo T h
variable {Z:Type}[TopologicalSpace Z][T2Space Z][CompactlyCoherentSpace Z]
variable (M:↥(Kᶜ)≃ₜZ)
variable (c d:J→Y A (K:=K))
variable (hc:∀t:J,‖A.symm (c t:ℂ)‖<r)(hd:∀t:J,‖A.symm (d t:ℂ)‖<r)
variable (u v:J→X)
include hr hr₁ hCore ha hb hc hd in
theorem actual_marked_to_raw_reflection
    (hChosen:PHom (M∘fullIncl A∘a) (M∘fullIncl A∘b))
    (hCA:PHom (M∘fullIncl A∘a) (M∘fullIncl A∘c))
    (hDB:PHom (M∘fullIncl A∘b) (M∘fullIncl A∘d))
    (hC:PHom (T∘c) u)(hD:PHom (T∘d) v):
    PHom u v:=by
  have h₀:=phom_map_homeo M.symm (phom_trans (phom_symm hCA) (phom_trans hChosen hDB))
  have hc':M.symm∘(M∘fullIncl A∘c)=fullIncl A∘c:=by
    funext t;exact M.symm_apply_apply (fullIncl A (c t))
  have hd':M.symm∘(M∘fullIncl A∘d)=fullIncl A∘d:=by
    funext t;exact M.symm_apply_apply (fullIncl A (d t))
  rw [hc',hd'] at h₀
  exact phom_trans (phom_symm hC) (phom_trans (actual_trim_class_reflect A r hr hr₁ hCore T c d hc hd h₀) hD)
end GeneralMultibrot.ActualPrimitiveTrimClassReflection
#print axioms GeneralMultibrot.ActualPrimitiveTrimClassReflection.actual_marked_to_raw_reflection
