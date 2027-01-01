/- Degree-only census of the true center fiber of the genuine
Linked class. This wraps the direct QC rigidity, not Thurston
uniqueness and not a cap count of unrelated polynomial roots. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedCenterKernelRigidity
public import GeneralMultibrot.ActualPrimitiveCenterRotationCensus

@[expose] public section
noncomputable section
open Set Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveLinkedCenterKernelRigidity
open GeneralMultibrot.ActualPrimitiveCenterRotationCensus
namespace GeneralMultibrot.ActualPrimitiveLinkedCenterKernelCensus
set_option autoImplicit false

theorem actual_linked_center_finite_census {d p:ℕ}(hd:2≤d){a:ℂ}
    (ha:IsCenter d a p){C:Set ℂ}
    (hC:∀c∈C,IsCenter d c p∧∃V:Set ℂ,Linked d p c V a∧
      Nonempty (ℂ≃ₜ↥V)∧0∈V∧∀i:Fin p,0 < i.val → criticalOrbit d c i.val∉V):
    C.Finite∧C.ncard≤d-1:=by
  apply actual_center_rotation_finite_census hd
  intro c hc
  obtain ⟨hcP,V,hL,⟨E⟩,h0,hAvoid⟩:=hC c hc
  exact actual_linked_center_rotation_rigidity hd ha hcP hL E h0 hAvoid

end GeneralMultibrot.ActualPrimitiveLinkedCenterKernelCensus
