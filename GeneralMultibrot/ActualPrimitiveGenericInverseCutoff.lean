/- Reconstructed generic proper-open surjectivity of each actual open
inverse component. Source requires new kernel validation. -/
module
public import GeneralMultibrot.TopologyCore
public import GeneralMultibrot.CanonicalFanNeighborhood
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot
namespace GeneralMultibrot.ActualPrimitiveGenericInverseCutoff
set_option autoImplicit false
set_option Elab.async false

theorem actual_open_component_onto {F:ℂ→ℂ}(hF:IsProperMap F)(hFo:IsOpenMap F)
    {V:Set ℂ}(hVo:IsOpen V)(hV:IsPreconnected V){x:ℂ}(hx:F x∈V):
    F '' connectedComponentIn (F⁻¹' V) x=V:=by
  let U:=connectedComponentIn (F⁻¹' V) x
  have ho:IsOpen (F⁻¹' V):=hVo.preimage hF.continuous
  have hUo:IsOpen U:=ho.connectedComponentIn
  have hU:U⊆F⁻¹' V:=connectedComponentIn_subset _ _
  have hm:F '' U⊆V:=by rintro _ ⟨z,hz,rfl⟩;exact hU hz
  have hc:closure U⊆U∪(F⁻¹' V)ᶜ:=by
    simpa only [U,compl_compl] using CutTopology.closure_comp (X:=ℂ) ho.isClosed_compl x
  have hcl:closure (F '' U)⊆F '' closure U:=
    closure_minimal (image_mono subset_closure) (hF.isClosedMap _ isClosed_closure)
  have hr:V⊆F '' U∪(closure (F '' U))ᶜ:=by
    intro y hy
    by_cases he:y∈closure (F '' U)
    · left
      obtain ⟨z,hz,rfl⟩:=hcl he
      exact ⟨z,(hc hz).resolve_right (fun hn=>hn hy),rfl⟩
    · exact Or.inr he
  have hd':Disjoint (F '' U) (closure (F '' U))ᶜ:=
    disjoint_left.2 fun y hy hn=>hn (subset_closure hy)
  exact hm.antisymm (hV.subset_left_of_subset_union (hFo _ hUo)
    isClosed_closure.isOpen_compl hd' hr ⟨F x,hx,mem_image_of_mem _ (mem_connectedComponentIn hx)⟩)
end GeneralMultibrot.ActualPrimitiveGenericInverseCutoff
