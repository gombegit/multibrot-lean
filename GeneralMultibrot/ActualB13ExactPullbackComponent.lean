/- A connected inverse component selected by a point depends only
on the corresponding target connected component. This applies to
finite physical ray puzzle regions, without assuming a covering is
globally injective or choosing a symbolic sheet. -/
module
public import Mathlib.Topology.Connected.Basic
@[expose] public section
open Set Function
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_preimage_selected_component_eq {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
    {f:X→Y}(hf:Continuous f){U:Set Y}{x:X}(hx:f x∈U):
    connectedComponentIn (f⁻¹'connectedComponentIn U (f x)) x=
      connectedComponentIn (f⁻¹'U) x:=by
  apply subset_antisymm
  · exact connectedComponentIn_mono x (preimage_mono (connectedComponentIn_subset _ _))
  · let C:=connectedComponentIn (f⁻¹'U) x
    have hxC:x∈C:=mem_connectedComponentIn hx
    have hC:IsPreconnected C:=isPreconnected_connectedComponentIn
    have hImg:IsPreconnected (f '' C):=hC.image f hf.continuousOn
    have hSub:f '' C⊆U:=by
      rintro y ⟨z,hz,rfl⟩
      exact (connectedComponentIn_subset (f⁻¹'U) x hz : z∈f⁻¹' U)
    have hIn:f '' C⊆connectedComponentIn U (f x):=
      hImg.subset_connectedComponentIn (mem_image_of_mem f hxC) hSub
    exact hC.subset_connectedComponentIn hxC (fun z hz=>hIn (mem_image_of_mem f hz))

end GeneralMultibrot.ActualNormalizedFilledEnd
