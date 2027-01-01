/- Exact finite disjoint true inverse island family inside one
selected actual cap, and connected complement after sewing. Each
selected island maps onto its entire target hole; no extra
noncritical branch, overlap or omitted critical fibre. -/
module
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

/-- Exact finite complete disjoint compact inverse islands within
the selected full original return cap. -/
theorem actual_selected_fine_island_family {d t:ℕ}(hd:2≤d){c:ℂ}
    {K L:Set ℂ}{x:ℂ}(hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x)
    {p:ℕ}(B:Fin p→Set ℂ)(b:Fin p→ℂ)
    (hB:∀i,IsCompact (B i))(hBc:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hb:∀i,b i∈B i)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hBL:∀i,B i⊆L):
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
    have hPre:A j.val⊆F⁻¹'L:=by rw[(hAz j.val).2];exact (connectedComponentIn_subset _ _).trans (preimage_mono (hBL _))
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

/-- Deleting a finite pairwise disjoint family of compact full
continua from a connected open ambient leaves it connected in
the preconnected sense. Each deletion uses the actual exterior
chart around that one full compact hole. -/
theorem actual_disjoint_holes_exterior_preconnected {ι:Type*}
    {U:Set ℂ}(hU:IsOpen U)(hUc:IsPreconnected U)
    (K:ι→Set ℂ)(hK:∀i,IsCompact (K i))(hKc:∀i,IsPreconnected (K i))
    (hKf:∀i,IsPreconnected (K i)ᶜ)(hKn:∀i,(K i).Nontrivial)
    (hKU:∀i,K i⊆U)(hDis:Pairwise (fun i j=>Disjoint (K i) (K j)))
    (s:Finset ι):
    IsPreconnected (U\⋃i∈s,K i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using hUc
  | @insert i s hi ih=>
    let V:=U\⋃j∈s,K j
    have hVo:IsOpen V:=hU.sdiff (s.isCompact_biUnion (fun j _=>hK j)).isClosed
    have hKV:K i⊆V:=by
      intro z hz;refine ⟨hKU i hz,?_⟩
      intro h
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      obtain ⟨hjs,hzj⟩:=mem_iUnion.1 hj
      exact disjoint_left.1 (hDis (show i≠j from fun he=>hi (he.symm ▸ hjs))) hz hzj
    obtain ⟨φ,θ,E⟩:=exterior_pair_exists (hK i) (hKc i) (hKf i) (hKn i)
    rw[Finset.set_biUnion_insert,show U\(K i∪⋃j∈s,K j)=V\K i by ext z;dsimp[V];simp only[mem_sdiff,mem_union,not_or];tauto]
    exact E.conn_sdiff (hK i).isClosed hVo ih hKV

/-- Actual filled annular end at any selected hole of a finite
disjoint compact family in an open bounded connected ambient,
with all other holes deleted. -/
theorem actual_filled_finite_hole_end {ι:Type*}[Fintype ι]
    {U:Set ℂ}(hU:IsOpen U)(hUb:IsBounded U)(hUc:IsPreconnected U)
    (K:ι→Set ℂ)(hK:∀i,IsCompact (K i))(hKc:∀i,IsPreconnected (K i))
    (hKf:∀i,IsPreconnected (K i)ᶜ)(hKn:∀i,(K i).Nontrivial)
    (hKU:∀i,K i⊆U)(hDis:Pairwise (fun i j=>Disjoint (K i) (K j)))
    (hYn:(U\⋃j,K j).Nonempty)(i:ι):
    Nonempty (FilledEnd (U\⋃j,K j) (K i)):=by
  classical
  let Y:=U\⋃j,K j
  have hYc:IsPreconnected Y:=by
    simpa using actual_disjoint_holes_exterior_preconnected hU hUc K hK hKc hKf hKn hKU hDis Finset.univ
  have hYo:IsOpen Y:=hU.sdiff (isCompact_iUnion hK).isClosed
  let O:=U\⋃j∈(Finset.univ.erase i),K j
  have hOo:IsOpen O:=hU.sdiff ((Finset.univ.erase i).isCompact_biUnion (fun j _=>hK j)).isClosed
  have hKO:K i⊆O:=by
    intro z hz
    refine ⟨hKU i hz,?_⟩
    intro h
    obtain ⟨j,hj⟩:=mem_iUnion.1 h
    obtain ⟨hj,hzj⟩:=mem_iUnion.1 hj
    exact disjoint_left.1 (hDis (Ne.symm (Finset.mem_erase.1 hj).1)) hz hzj
  have hOY:O\K i⊆Y:=by
    intro z hz;refine ⟨hz.1.1,?_⟩
    intro h
    obtain ⟨j,hzj⟩:=mem_iUnion.1 h
    by_cases he:j=i
    · exact hz.2 (he ▸ hzj)
    · exact hz.1.2 (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨Finset.mem_erase.2 ⟨he,Finset.mem_univ _⟩,hzj⟩⟩)
  exact actual_filled_end_exists (hK i) (hKc i) (hKf i) (hKn i) hYo (hUb.subset sdiff_subset)
    hYc hYn (fun z hz h=>hz.2 (mem_iUnion.2 ⟨i,h⟩)) ⟨O,hOo,hKO,hOY⟩

end GeneralMultibrot.ActualDLSewnFineIslandFamily
