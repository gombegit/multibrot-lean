/- Exact finite disjoint true inverse island family inside one
selected actual cap, and connected complement after sewing. Each
selected island maps onto its entire target hole; no extra
noncritical branch, overlap or omitted critical fibre. -/
module
public import GeneralMultibrot.ActualDLSewnFineIslandFamily
public import GeneralMultibrot.CanonicalActualFineIslandFamily
public import GeneralMultibrot.ActualDLThinInversePetalFamily
public import GeneralMultibrot.ActualDLFilledPrunedTreeCover
public import GeneralMultibrot.ActualFilledEndExistence
@[expose] public section
noncomputable section
open Set Function Topology Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualDLThinInversePetalFamily GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData
namespace GeneralMultibrot.ActualDLSewnFineIslandFamily
set_option maxHeartbeats 2100000

theorem actual_selected_global_refined_island_family {d t:ℕ}(hd:2≤d){c:ℂ}
    {K L:Set ℂ}{x:ℂ}(hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x)
    {p:ℕ}(B:Fin p→Set ℂ)(b:Fin p→ℂ)
    (hB:∀i,IsCompact (B i))(hBc:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hb:∀i,b i∈B i)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hBL:∀i,(B i∩L).Nonempty→B i⊆L):
    ∃κ:Type,∃hκ:Fintype κ,∃i:κ→Fin p,∃Q:κ→Set ℂ,
      (∀j,Q j⊆K∧IsCompact (Q j)∧IsConnected (Q j)∧IsPreconnected (Q j)ᶜ∧(Q j).Nontrivial∧
        ((criticalIter d c)^[t]) ''Q j=B (i j)∧
        ∀z∈Q j,Q j=connectedComponentIn (((criticalIter d c)^[t])⁻¹'B (i j)) z)∧
      Pairwise (fun j k=>Disjoint (Q j) (Q k))∧
      (⋃j,Q j)=K∩((criticalIter d c)^[t])⁻¹'(⋃i,B i):=by
  classical
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  obtain ⟨m,A,i,z,hAz,hA,hDis,hU⟩:=actual_fine_island_family hd c t B b hB (fun j=>(hBc j).isPreconnected) hBf hBn hb hBd
  let κ:= {j:Fin m // ((A j)∩K).Nonempty}
  have hSub(j:κ):A j.val⊆K:=by
    obtain ⟨u,huA,huK⟩:=j.2
    have hK':K=connectedComponentIn (F⁻¹'L) u:=hK.trans (connectedComponentIn_eq (hK ▸ huK))
    have huB:F u∈B (i j.val):=
      connectedComponentIn_subset (F⁻¹'B (i j.val)) (z j.val) ((hAz j.val).2 ▸ huA)
    have huL:F u∈L:=connectedComponentIn_subset (F⁻¹'L) x (hK ▸ huK)
    have hPre:A j.val⊆F⁻¹'L:=by
      rw[(hAz j.val).2]
      exact (connectedComponentIn_subset _ _).trans (preimage_mono (hBL _ ⟨F u,huB,huL⟩))
    intro w hw;exact hK'.symm ▸ ((hA j.val).2.1.subset_connectedComponentIn huA hPre hw)
  refine ⟨κ,inferInstance,fun j=>i j.val,fun j=>A j.val,?_,?_,?_⟩
  · intro j
    have hConn:IsConnected (A j.val):=⟨(hA j.val).2.2.2.nonempty,(hA j.val).2.1⟩
    have hOnto:F ''A j.val=B (i j.val):=by
      rw[(hAz j.val).2]
      exact actual_iterate_full_component_surj hd c (hB _) (hBc _) (hBf _) (hBn _) t _ (hAz _).1
    exact ⟨hSub j,(hA _).1,hConn,(hA _).2.2.1,(hA _).2.2.2,hOnto,
      fun v hv=>(hAz j.val).2.trans (connectedComponentIn_eq ((hAz j.val).2 ▸ hv))⟩
  · intro j k hne
    exact hDis j.val k.val (fun h=>hne (Subtype.ext h))
  · ext v;constructor
    · intro hv
      obtain ⟨j,hj⟩:=mem_iUnion.1 hv
      exact ⟨hSub j hj,hU ▸ mem_iUnion.2 ⟨j.val,hj⟩⟩
    · rintro ⟨hvK,hv⟩
      obtain ⟨j,hj⟩:=mem_iUnion.1 (hU.symm ▸ hv)
      exact mem_iUnion.2 ⟨⟨j,⟨v,hj,hvK⟩⟩,hj⟩


end GeneralMultibrot.ActualDLSewnFineIslandFamily
