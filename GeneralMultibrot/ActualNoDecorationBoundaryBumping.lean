/- Boundary bumping for a compact continuum, with NO assumption of
local connectedness of that continuum. Use a compact neighborhood of
the component, equality of that component in the neighborhood, and
compact Hausdorff clopen/quasicomponent separation. -/
module
public import GeneralMultibrot.TauCeti.Topology.ConnectedComponents
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open TauCeti
namespace GeneralMultibrot.ActualNoDecorationBoundaryBumping
set_option maxHeartbeats 2500000

theorem actual_compact_continuum_boundary_bumping
    {K S:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)(hS:IsClosed S)
    (hMeet:(K∩S).Nonempty){x:ℂ}(hx:x∈K\S):
    ∃h∈K∩S,h∈closure (connectedComponentIn (K\S) x):=by
  let X:=connectedComponentIn (K\S) x
  have hxX:x∈X:=mem_connectedComponentIn hx
  have hXK:X⊆K:=(connectedComponentIn_subset _ _).trans (fun _ hz=>hz.1)
  have hClK:closure X⊆K:=closure_minimal hXK hK.isClosed
  by_contra! hBad
  have hAvoid:closure X⊆Sᶜ:=by
    intro z hz hzS
    exact hBad z ⟨hClK hz,hzS⟩ hz
  have hXeq:closure X=X:=by
    apply subset_antisymm _ subset_closure
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hxX) (fun z hz=>⟨hClK hz,hAvoid hz⟩)
  have hXc:IsCompact X:=hXeq ▸ hK.of_isClosed_subset isClosed_closure hClK
  obtain ⟨O,hOo,hXO,hOCl,hOc⟩:=exists_open_between_and_isCompact_closure hXc hS.isOpen_compl
    (hXeq ▸ hAvoid)
  let B:=K∩closure O
  have hBc:IsCompact B:=hK.inter_right isClosed_closure
  have hxB:x∈B:=⟨hx.1,subset_closure (hXO hxX)⟩
  have hBX:B⊆K\S:=fun z hz=>⟨hz.1,hOCl hz.2⟩
  have hXeqB:connectedComponentIn B x=X:=
    (connectedComponentIn_mono x hBX).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxX
        (fun z hz=>⟨hXK hz,subset_closure (hXO hz)⟩))
  letI:CompactSpace B:=isCompact_iff_compactSpace.1 hBc
  let b:B:=⟨x,hxB⟩
  have hImage:((↑):B→ℂ) '' connectedComponent b=X:=by
    rw[←connectedComponentIn_eq_image hxB,hXeqB]
  obtain ⟨T,hT,hBT,hTO⟩:=TauCeti.exists_isClopen_between_connectedComponent b
    (hOo.preimage continuous_subtype_val) (fun z hz=>hXO (hImage ▸ mem_image_of_mem _ hz))
  let C:Set ℂ:=((↑):B→ℂ) ''T
  have hCc:IsCompact C:=hT.isClosed.isCompact.image continuous_subtype_val
  have hCK:C⊆K:=by rintro _ ⟨z,_,rfl⟩;exact z.2.1
  have hCO:C⊆O:=by rintro _ ⟨z,hz,rfl⟩;exact hTO hz
  have hxC:x∈C:=⟨b,hBT mem_connectedComponent,rfl⟩
  obtain ⟨V,hVo,hVT⟩:=isOpen_induced_iff.1 hT.isOpen
  have hCeq:C=K∩(O∩V):=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨w.2.1,hTO hw,?_⟩
      exact (show w∈((↑):B→ℂ)⁻¹'V by rwa[hVT])
    · rintro ⟨hzK,hzO,hzV⟩
      let w:B:=⟨z,hzK,subset_closure hzO⟩
      refine ⟨w,?_,rfl⟩
      rw[←hVT]
      exact hzV
  have hCov:K⊆(O∩V)∪Cᶜ:=by
    intro z hz
    by_cases h:z∈C
    · exact Or.inl (hCeq ▸ h).2
    · exact Or.inr h
  have hDis:K∩((O∩V)∩Cᶜ)=∅:=by
    rw[eq_empty_iff_forall_notMem]
    rintro z ⟨h,h',hn⟩
    exact hn (hCeq.symm ▸ ⟨h,h'⟩)
  rcases (isPreconnected_iff_subset_of_disjoint.1 hConn) (O∩V) Cᶜ (hOo.inter hVo)
    hCc.isClosed.isOpen_compl hCov hDis with h|h
  · obtain ⟨z,hzK,hzS⟩:=hMeet
    exact (hOCl (subset_closure (h hzK).1)) hzS
  · exact h (hx.1) hxC

end GeneralMultibrot.ActualNoDecorationBoundaryBumping
