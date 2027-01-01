/- Actual unsmoothed core-level nesting for a primitive phase return.
Unlike positive smoothing neighborhoods, the genuine iterated compact
core components persist as whole components in every higher level.
This is the relative-clopen interface for coarsening the same retained
proper walk; no local connectivity of the little Julia sets is used. -/
module
public import GeneralMultibrot.PrimitiveActualCycleDiagram
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PrimitiveActualCycleDiagram
namespace GeneralMultibrot.ActualPrimitiveCoreNesting
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {d p:ℕ}[NeZero p]{c:ℂ}{U:Set ℂ}{K:Fin p→Set ℂ}
local notation "f"=>criticalIter d c

def coreLevel (n:ℕ):Set ℂ := f^[n] ⁻¹' ⋃i,K i

variable (M:PolynomialPhaseNeighborhoods d p c U K)

/-- The actual original cores form an open relative part of their
one-step full preimage: the separating neighborhoods are the real
polynomial inverse components, not abstract disk labels. -/
theorem actual_core_relative_open_zero:
    (⋃i,K i)=f ⁻¹' (⋃i,K i)∩⋃i,M.W i:=by
  ext z
  simp only [mem_preimage,mem_inter_iff,mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨⟨next i,M.Kmap i hi⟩,⟨i,M.KW i hi⟩⟩
  · rintro ⟨⟨j,hj⟩,⟨i,hi⟩⟩
    have hV:f z∈M.V (next i):=M.Wpre i hi
    have hjV:f z∈M.V j:=M.Ksub j hj
    have he:j=next i:=by
      by_contra hn
      exact Set.disjoint_left.mp (M.Vdisj j (next i) hn) hjV hV
    subst j
    refine ⟨i,?_⟩
    rw [M.core i]
    exact ⟨hi,hj⟩

/-- At each finite iterate, the older union is relatively open in the
newer genuine filled-core union. The proof uses the actual polynomial
preimage of its previous exact relative-open description. -/
public theorem actual_coreLevel_relative_open (M:PolynomialPhaseNeighborhoods d p c U K) (n:ℕ):
    ∃O:Set ℂ,IsOpen O∧coreLevel (d:=d) (c:=c) (K:=K) n=
      coreLevel (d:=d) (c:=c) (K:=K) (n+1)∩O:=by
  let O:=f^[n]⁻¹' (⋃i,M.W i)
  have hWo (i:Fin p):IsOpen (M.W i):=
    ((M.Vopen (next i)).preimage (LittleCycleDynamics.iterate_holo d c 1).continuous).connectedComponentIn
  have hO:IsOpen O:=(isOpen_iUnion hWo).preimage (LittleCycleDynamics.iterate_holo d c n).continuous
  refine ⟨O,hO,?_⟩
  ext z
  change f^[n] z∈(⋃i,K i) ↔ f^[n+1] z∈(⋃i,K i)∧f^[n] z∈(⋃i,M.W i)
  rw [Function.iterate_succ_apply']
  exact Set.ext_iff.mp (actual_core_relative_open_zero M) (f^[n] z)

/-- Closedness is from the actual compact/closed little fills and
continuity of the actual polynomial iteration. -/
theorem actual_coreLevel_closed (hK:∀i,IsClosed (K i))(n:ℕ):
    IsClosed (coreLevel (d:=d) (c:=c) (K:=K) n):=
  (isClosed_iUnion_of_finite hK).preimage (LittleCycleDynamics.iterate_holo d c n).continuous

/-- A lower-level core component is literally unchanged as a component
of the next level, rather than merely included in a larger component.
This remains true for arbitrary non-locally connected full cores. -/
public theorem actual_core_component_step (M:PolynomialPhaseNeighborhoods d p c U K) (hK:∀i,IsClosed (K i))(n:ℕ){x:ℂ}
    (hx:x∈coreLevel (d:=d) (c:=c) (K:=K) n):
    connectedComponentIn (coreLevel (d:=d) (c:=c) (K:=K) n) x=
      connectedComponentIn (coreLevel (d:=d) (c:=c) (K:=K) (n+1)) x:=by
  let A:=coreLevel (d:=d) (c:=c) (K:=K) n
  let B:=coreLevel (d:=d) (c:=c) (K:=K) (n+1)
  obtain ⟨O,hO,hAB⟩:=actual_coreLevel_relative_open M n
  have hAB':A=B∩O:=hAB
  have hSub:A⊆B:=by rw [hAB'];exact inter_subset_left
  let xB:B:=⟨x,hSub hx⟩
  let C:Set B:=Subtype.val ⁻¹' A
  have hC:IsClopen C:=by
    have hCclose:IsClosed C:=(actual_coreLevel_closed (d:=d) (c:=c) hK n).preimage continuous_subtype_val
    have hCE:C=Subtype.val ⁻¹' O:=by
      ext y
      change y.val∈A↔y.val∈O
      rw [hAB']
      exact ⟨fun h=>h.2,fun h=>⟨y.property,h⟩⟩
    exact ⟨hCclose,hCE.symm ▸ hO.preimage continuous_subtype_val⟩
  have hCC:connectedComponent xB⊆C:=hC.connectedComponent_subset hx
  have hAll:connectedComponentIn B x⊆A:=by
    intro y hy
    rw [connectedComponentIn_eq_image (hSub hx)] at hy
    obtain ⟨z,hz,rfl⟩:=hy
    exact hCC hz
  exact subset_antisymm (connectedComponentIn_mono x hSub)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (hSub hx)) hAll)

end GeneralMultibrot.ActualPrimitiveCoreNesting

#check GeneralMultibrot.ActualPrimitiveCoreNesting.actual_core_component_step
#print axioms GeneralMultibrot.ActualPrimitiveCoreNesting.actual_core_component_step
