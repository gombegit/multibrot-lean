/- Exact full intermediate preimage component under proper open
physical iterates. This is the source of the selected Wi=f^[i]W0,
rather than an arbitrary image neighborhood. -/
module
public import GeneralMultibrot.CanonicalIdealA
public import Mathlib.Topology.Maps.Proper.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_open_component_closure_inside {S:Set ℂ}(hS:IsOpen S){x z:ℂ}
    (hz:z∈closure (connectedComponentIn S x))(hzS:z∈S):
    z∈connectedComponentIn S x:=by
  by_contra h
  let C:=connectedComponentIn S x
  let O:=connectedComponentIn S z
  have hOo:IsOpen O:=hS.connectedComponentIn
  have hzO:z∈O:=mem_connectedComponentIn hzS
  obtain ⟨w,hwO,hwC⟩:=mem_closure_iff_nhds.1 hz _ (hOo.mem_nhds hzO)
  have hEq:C=O:=(connectedComponentIn_eq hwC).trans (connectedComponentIn_eq hwO).symm
  apply h
  change z∈C
  rw[hEq]
  exact hzO

theorem actual_proper_open_preimage_component_onto {f:ℂ→ℂ}
    (hf:IsProperMap f)(ho:IsOpenMap f)
    {V:Set ℂ}(hVo:IsOpen V)(hV:IsPreconnected V){x:ℂ}(hx:f x∈V):
    f '' connectedComponentIn (f ⁻¹'V) x=V:=by
  let C:=connectedComponentIn (f ⁻¹'V) x
  have hS:IsOpen (f ⁻¹'V):=hVo.preimage hf.continuous
  have hCo:IsOpen C:=hS.connectedComponentIn
  have hC:C⊆f ⁻¹'V:=connectedComponentIn_subset _ _
  have hm:f '' C⊆V:=by rintro _ ⟨z,hz,rfl⟩;exact hC hz
  have hcl:closure (f '' C)⊆f '' closure C:=
    closure_minimal (image_mono subset_closure) (hf.isClosedMap _ isClosed_closure)
  have hr:V⊆f '' C∪(closure (f '' C))ᶜ:=by
    intro y hy
    by_cases he:y∈closure (f '' C)
    · left
      obtain ⟨z,hz,rfl⟩:=hcl he
      exact ⟨z,actual_open_component_closure_inside hS hz hy,rfl⟩
    · exact Or.inr he
  have hD:Disjoint (f '' C) (closure (f '' C))ᶜ:=
    disjoint_left.2 fun y hy hn=>hn (subset_closure hy)
  exact hm.antisymm (hV.subset_left_of_subset_union (ho _ hCo) isClosed_closure.isOpen_compl hD hr
    ⟨f x,hx,mem_image_of_mem _ (mem_connectedComponentIn hx)⟩)

/-- The image of the full selected preimage of a connected open
region is exactly its intermediate component. -/
theorem actual_proper_open_intermediate_component {f g:ℂ→ℂ}
    (hf:IsProperMap f)(hfo:IsOpenMap f)(hg:Continuous g)
    {V:Set ℂ}(hV:IsOpen V){x:ℂ}(hx:g (f x)∈V):
    f '' connectedComponentIn ((g∘f) ⁻¹'V) x=connectedComponentIn (g ⁻¹'V) (f x):=by
  let S:=(g∘f) ⁻¹'V
  let A:=connectedComponentIn S x
  let C:=connectedComponentIn (g ⁻¹'V) (f x)
  have hxS:x∈S:=hx
  have hxC:f x∈C:=mem_connectedComponentIn hx
  have hAC:f '' A⊆C:=
    (isPreconnected_connectedComponentIn.image f hf.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn hxS)) (by
        rintro _ ⟨z,hz,rfl⟩;exact connectedComponentIn_subset S x hz)
  have hA:A⊆f ⁻¹'C:=fun z hz=>hAC (mem_image_of_mem f hz)
  have hComp:A=connectedComponentIn (f ⁻¹'C) x:=by
    refine subset_antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hxS) hA) ?_
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hxC)
      ((connectedComponentIn_subset _ _).trans (preimage_mono (connectedComponentIn_subset _ _)))
  change f '' A=C
  rw[hComp]
  exact actual_proper_open_preimage_component_onto hf hfo (hV.preimage hg).connectedComponentIn
    isPreconnected_connectedComponentIn hxC

end GeneralMultibrot.ActualNormalizedFilledEnd
