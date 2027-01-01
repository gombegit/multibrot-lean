/-
Private general-degree Multibrot. A genuine compact connected inverse
island is relatively open in the entire compact polynomial preimage.
Compact quasi-component separation and finite actual fibers prove
this without any LC or finite geometric covering assumption.
-/
module
public import GeneralMultibrot.ActualLittleConnected
public import GeneralMultibrot.PrimitiveMarkedContacts
public import GeneralMultibrot.ActualMarkedPreimageIsolation
public import Mathlib.Topology.LocalAtTarget

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.PrimitiveMarkedContacts GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.LittleReturnGeometry
noncomputable section
namespace GeneralMultibrot.ActualCompactInverseIslandClopen
set_option maxHeartbeats 1700000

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

/-- Exact local component-isolation for an arbitrary actual iterate
and compact connected target, at ANY point of the complete inverse. -/
theorem actual_compact_inverse_component_locally_isolated {d:ℕ}(hd:2≤d)(c:ℂ)(t:ℕ)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K){z:ℂ}
    (hz:((criticalIter d c)^[t]) z∈K) :
    ∀ᶠ w in 𝓝 z,((criticalIter d c)^[t]) w∈K→
      w∈connectedComponentIn (((criticalIter d c)^[t]) ⁻¹' K) z := by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let X:=F⁻¹' K
  have hF:Continuous F:=return_continuous d c t
  have hX:IsCompact X:=Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hF) (iterate_preimage_bounded hd c t hK.isBounded)
  haveI:CompactSpace X:=isCompact_iff_compactSpace.1 hX
  haveI:PreconnectedSpace K:=isPreconnected_iff_preconnectedSpace.1 hConn
  let f:X→K:=K.restrictPreimage F
  have hf:Continuous f:=(hF.comp continuous_subtype_val).subtype_mk _
  have hFo:IsOpenMap f:=(iterate_isOpenMap hd c t).restrictPreimage K
  have hFinite(y:K):(f⁻¹' {y}).Finite:=by
    have h:=actual_iterate_finite_fiber hd c t y.1
    exact (h.preimage Subtype.val_injective.injOn).subset fun w hw=>congrArg Subtype.val (mem_singleton_iff.1 hw)
  let z':X:=⟨z,hz⟩
  have hCl:IsClopen (connectedComponent z'):=compact_open_component_clopen hf hFo hFinite z'
  obtain ⟨O,hO,hEq⟩:=isOpen_induced_iff.1 hCl.isOpen
  have hz':z'∈Subtype.val ⁻¹' O:=hEq.symm ▸ (show z'∈connectedComponent z' from mem_connectedComponent)
  have hzO:z∈O:=hz'
  filter_upwards [hO.mem_nhds hzO] with w hw hFw
  rw [connectedComponentIn_eq_image (show z∈X from hz)]
  exact ⟨⟨w,hFw⟩,hEq ▸ (show (⟨w,hFw⟩:X)∈Subtype.val ⁻¹' O from hw),rfl⟩

end GeneralMultibrot.ActualCompactInverseIslandClopen
