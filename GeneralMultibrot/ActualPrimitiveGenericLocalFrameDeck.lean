/- True coordinatewise deck label of an actual local transported
regular frame, independent of the analytic source. -/
module
public import GeneralMultibrot.PrimitiveActualGaloisIslands
@[expose] public section
noncomputable section
open Set Topology Filter Function
open GeneralMultibrot.ActualMonodromyQA GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisIslands
namespace GeneralMultibrot.ActualPrimitiveGenericLocalFrameDeck
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
variable {E X:Type}[TopologicalSpace E][TopologicalSpace X][LocallyPathConnectedSpace X]
variable {P:E→X}(hp:IsCoveringMap P){x₀:X}{m:ℕ}
variable (u:Fin (m+1)≃↥(P⁻¹'{x₀}))
variable {C:Set X}(x:C)(γ:Path.Homotopic.Quotient x₀ (x:X))
theorem actual_local_deck_marker (σ g:G hp (x₀:=x₀)):
    deck hp u σ (localFrame hp u x γ g).val=(localFrame hp u x γ (g*σ⁻¹)).val:=by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change (localFrame hp u x γ g).val.val.val (reorder hp u σ j)=(localFrame hp u x γ (g*σ⁻¹)).val.val.val j
  have h1:=congrArg Subtype.val (coordinate_localFrame hp u x γ g (reorder hp u σ j))
  have h2:=congrArg Subtype.val (coordinate_localFrame hp u x γ (g*σ⁻¹) j)
  change (localFrame hp u x γ g).val.val.val (reorder hp u σ j)=
    (((fiberTransport hp γ.symm).symm (g.val (u (reorder hp u σ j)))):E) at h1
  change (localFrame hp u x γ (g*σ⁻¹)).val.val.val j=
    (((fiberTransport hp γ.symm).symm ((g*σ⁻¹).val (u j))):E) at h2
  rw[h1,h2,reorder_apply]
  rfl
end GeneralMultibrot.ActualPrimitiveGenericLocalFrameDeck
