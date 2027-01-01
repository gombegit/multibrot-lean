/- Degree-neutral compact finite-fiber inverse component core, factored
from the original checkpoint theorem to avoid unrelated little-return
imports. Actual verified theorem body retained literally. -/
module
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Clopen
@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace GeneralMultibrot.ActualPrimitiveCompactFiberComponents
set_option autoImplicit false
set_option maxHeartbeats 2500000
/-- A clopen neighborhood of one compact-space component avoids any
disjoint compact set. -/
theorem clopen_component_avoids_compact {X:Type*}[TopologicalSpace X][T2Space X][CompactSpace X]
    {x:X}{K:Set X}(hK:IsCompact K)(hDis:Disjoint K (connectedComponent x)) :
    ∃ U:Set X,IsClopen U∧x∈U∧Disjoint K U := by
  rw [connectedComponent_eq_iInter_isClopen] at hDis
  obtain ⟨T,hT⟩:=hK.elim_finite_subfamily_closed
    (fun s:{s:Set X // IsClopen s∧x∈s}=>(s:Set X))
    (fun s=>s.2.1.isClosed) hDis
  exact ⟨⋂s∈T,(s:Set X),isClopen_biInter_finset (fun s _=>s.2.1),
    mem_iInter₂.2 (fun s _=>s.2.2),hT⟩

/-- Continuous open finite-fiber maps of a compact space onto a
connected Hausdorff target map EVERY component onto that target. -/
theorem compact_open_component_onto {X Y:Type*}
    [TopologicalSpace X][T2Space X][CompactSpace X][TopologicalSpace Y][T2Space Y][PreconnectedSpace Y]
    {f:X→Y}(hf:Continuous f)(hFo:IsOpenMap f)(hFinite:∀y:Y,(f⁻¹' {y}).Finite)
    (x:X)(y:Y):∃z∈connectedComponent x,f z=y := by
  by_contra hNo
  let K:=f⁻¹' ({y}:Set Y)
  have hDis:Disjoint K (connectedComponent x):=disjoint_left.2 (fun z hz hC=>hNo ⟨z,hC,hz⟩)
  obtain ⟨U,hU,hxU,hKU⟩:=clopen_component_avoids_compact (hFinite y).isCompact hDis
  have hCl:IsClopen (f '' U):=⟨hf.isClosedMap _ hU.isClosed,hFo _ hU.isOpen⟩
  have hAll:f '' U=univ:=hCl.eq_univ ((show U.Nonempty from ⟨x,hxU⟩).image f)
  obtain ⟨z,hz,he⟩:y∈f '' U:=hAll.symm ▸ mem_univ y
  exact disjoint_left.1 hKU he hz

/-- Every component of the compact inverse of a connected target is
actually clopen in the complete compact inverse. -/
theorem compact_open_component_clopen {X Y:Type*}
    [TopologicalSpace X][T2Space X][CompactSpace X][TopologicalSpace Y][T2Space Y][PreconnectedSpace Y]
    {f:X→Y}(hf:Continuous f)(hFo:IsOpenMap f)(hFinite:∀y:Y,(f⁻¹' {y}).Finite)
    (x:X):IsClopen (connectedComponent x) := by
  let S:=f⁻¹' ({f x}:Set Y)\connectedComponent x
  have hS:IsCompact S:=((hFinite (f x)).subset sdiff_subset).isCompact
  have hDis:Disjoint S (connectedComponent x):=disjoint_sdiff_left
  obtain ⟨U,hU,hxU,hSU⟩:=clopen_component_avoids_compact hS hDis
  have hCU:connectedComponent x⊆U:=hU.connectedComponent_subset hxU
  have hUC:U⊆connectedComponent x:=by
    intro z hz
    obtain ⟨w,hw,he⟩:=compact_open_component_onto hf hFo hFinite z (f x)
    have hwU: w∈U:=(hU.connectedComponent_subset hz) hw
    have hwC:w∈connectedComponent x:=by
      by_contra hN
      exact disjoint_left.1 hSU ⟨he,hN⟩ hwU
    have hEq:connectedComponent z=connectedComponent w:=connectedComponent_eq hw
    have hEq':connectedComponent x=connectedComponent w:=connectedComponent_eq hwC
    rw [hEq',←hEq]
    exact mem_connectedComponent
  exact (hCU.antisymm hUC).symm ▸ hU


end GeneralMultibrot.ActualPrimitiveCompactFiberComponents
