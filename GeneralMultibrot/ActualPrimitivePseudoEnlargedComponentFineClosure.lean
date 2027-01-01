/- The exact small physical component is the intersection of its
enlarged cover component with the original open small mark. The
closure is also the literal intersection over its closed small mark
when the latter remains inside the enlarged open mark. This uses
actual covering openness, not a topological drawing of the islands. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoNestedIslandCover
public import Mathlib.Topology.LocalAtTarget
@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace GeneralMultibrot.ActualPrimitivePseudoEnlargedComponentFineClosure
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X S:Type*}[TopologicalSpace X][LocallyPathConnectedSpace X][TopologicalSpace S]
variable {G:S→X}(hG:IsCoveringMap G){small large:Set X}
variable (hsub:small⊆large){x:S}(hx:G x∈small)
variable (hReflect:∀u v:S,G u∈small→G v∈small→v∈connectedComponentIn (G ⁻¹' large) u→
  v∈connectedComponentIn (G ⁻¹' small) u)

include hsub hx hReflect in
theorem actual_fine_open_inter:
    connectedComponentIn (G ⁻¹' small) x =
      connectedComponentIn (G ⁻¹' large) x ∩ G ⁻¹' small:=by
  apply subset_antisymm
  · exact subset_inter (connectedComponentIn_mono x (preimage_mono hsub)) (connectedComponentIn_subset _ _)
  · intro y hy
    exact hReflect x y hx hy.2 hy.1

include hG in
lemma actual_cover_preimage_closure (D:Set X):closure (G ⁻¹' D)=G ⁻¹' closure D:=by
  exact (hG.isOpenMap.preimage_closure_eq_closure_preimage hG.continuous D).symm

include hG hsub hx hReflect in
/-- No unproved absence of limiting components: the enlarged component
is relatively closed in the enlarged open cover. Every point above
the fine boundary is approximated by the fine component, using the
open physical cover in that same enlarged component. -/
theorem actual_fine_closed_inter (hLarge:IsOpen large)(hCl:closure small⊆large):
    closure (connectedComponentIn (G ⁻¹' small) x) =
      connectedComponentIn (G ⁻¹' large) x ∩ G ⁻¹' closure small:=by
  let V:=G ⁻¹' large
  let J:=connectedComponentIn V x
  letI:LocallyPathConnectedSpace S:=hG.isLocalHomeomorph.locallyPathConnectedSpace
  have hJO:IsOpen J:=(hLarge.preimage hG.continuous).connectedComponentIn
  have hXV:x∈V:=hsub hx
  have hJC:IsClosed (Subtype.val ⁻¹' J:Set V):=by
    change IsClosed (Subtype.val ⁻¹' connectedComponentIn V x : Set V)
    rw [connectedComponentIn_eq_image hXV,preimage_image_eq _ Subtype.val_injective]
    exact isClosed_connectedComponent
  have hF:=actual_fine_open_inter hsub hx hReflect
  rw[hF]
  apply subset_antisymm
  · intro z hz
    have hz₀:z∈G ⁻¹' closure small:=closure_minimal
      ((inter_subset_right : J∩G ⁻¹' small⊆G ⁻¹' small).trans (preimage_mono subset_closure))
      (isClosed_closure.preimage hG.continuous) hz
    have hzV:z∈V:=hCl hz₀
    have hzJ:z∈closure J:=closure_mono inter_subset_left hz
    have he:⟨z,hzV⟩∈closure (Subtype.val ⁻¹' J:Set V):=by
      rw [←(hLarge.preimage hG.continuous).isOpenMap_subtype_val.preimage_closure_eq_closure_preimage continuous_subtype_val]
      exact hzJ
    rw [hJC.closure_eq] at he
    exact ⟨he,hz₀⟩
  · rintro z ⟨hzJ,hzCl⟩
    have hz:=show z∈closure (G ⁻¹' small) from
      (actual_cover_preimage_closure hG small).symm ▸ hzCl
    rw[mem_closure_iff_nhds]
    intro W hW
    obtain ⟨w,hw,hws⟩:=mem_closure_iff_nhds.1 hz (W∩J) (inter_mem hW (hJO.mem_nhds hzJ))
    exact ⟨w,hw.1,hw.2,hws⟩
end GeneralMultibrot.ActualPrimitivePseudoEnlargedComponentFineClosure
