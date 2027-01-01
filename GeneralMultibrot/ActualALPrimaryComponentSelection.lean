/- Exact connected component selection for a forward invariant
compact family in its exhaustive full inverse component list. -/
module
public import GeneralMultibrot.ActualALAllIslandDegree
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace GeneralMultibrot.ActualALPrimaryComponentSelection
set_option maxHeartbeats 800000
variable {X ι κ:Type}[TopologicalSpace X]
variable (F:X→X)(B:ι→Set X)(C:κ→Set X)(idx:κ→ι)(anchor:κ→X)
variable (hComp:∀k,C k=connectedComponentIn (F⁻¹'B (idx k)) (anchor k))
variable (hUnion:(⋃k,C k)=F⁻¹'(⋃i,B i))
variable (hConn:∀i,IsPreconnected (B i))(hN:∀i,(B i).Nonempty)
variable (hD:Pairwise (Disjoint on B))(hInv:∀i,MapsTo F (B i) (B i))
include hComp hUnion hConn hN hD hInv in
theorem actual_primary_component(i:ι):∃k,idx k=i∧B i⊆C k:=by
  obtain ⟨z,hz⟩:=hN i
  have hAll:z∈⋃k,C k:=by rw[hUnion];exact mem_iUnion.2 ⟨i,hInv i hz⟩
  obtain ⟨k,hk⟩:=mem_iUnion.1 hAll
  have hk':z∈connectedComponentIn (F⁻¹'B (idx k)) (anchor k):=hComp k ▸ hk
  have hFz:F z∈B (idx k):=connectedComponentIn_subset (F⁻¹'B (idx k)) _ hk'
  have hI:idx k=i:=by by_contra hn;exact disjoint_left.1 (hD hn) hFz (hInv i hz)
  have he:C k=connectedComponentIn (F⁻¹'B i) (anchor k):=by rw[hComp,hI]
  have hk'':z∈connectedComponentIn (F⁻¹'B i) (anchor k):=he ▸ hk
  have hE:=connectedComponentIn_eq hk''
  refine ⟨k,hI,?_⟩
  rw[he,hE]
  exact (hConn i).subset_connectedComponentIn hz (hInv i)
end GeneralMultibrot.ActualALPrimaryComponentSelection
