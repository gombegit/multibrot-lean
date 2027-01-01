/- Actual finite compact inverse partition at every depth, with literal
old components retained as entire components. Reconstructed proof;
fresh kernel validation pending. -/
module
public import GeneralMultibrot.ActualPrimitiveGenericCoreNesting
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveGenericInverseParts
open GeneralMultibrot.ActualPrimitiveGenericCoreNesting
namespace GeneralMultibrot.ActualPrimitivePartTowerExistence
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3300000

/-- A connected subset of the precise finite disjoint compact partition
lies in one actual piece if it meets that piece. -/
theorem actual_subset_part {K X:Set ℂ}(P:Parts K)(hX:IsPreconnected X)(hXK:X⊆K)
    (i:Fin P.n){z:ℂ}(hz:z∈X)(hzi:z∈P.E i):
    X⊆P.E i:=by
  let B:=⋃j:{j:Fin P.n//j≠i},P.E j.val
  have hBc:IsClosed B:=isClosed_iUnion_of_finite fun j=>(P.compact j.val).isClosed
  have hDis:Disjoint (P.E i) B:=by
    refine disjoint_left.2 ?_
    intro w hw hwB
    obtain ⟨j,hj⟩:=mem_iUnion.1 hwB
    exact disjoint_left.1 (P.disj (Ne.symm j.property)) hw hj
  have hCover:X⊆P.E i∪B:=by
    intro w hw
    have hwK:=hXK hw
    rw[P.actual_whole_union] at hwK
    obtain ⟨j,hj⟩:=mem_iUnion.1 hwK
    by_cases he:j=i
    · exact Or.inl (he▸hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j,he⟩,hj⟩)
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hX) (P.E i) B
      (P.compact i).isClosed hBc hCover (by rw[hDis.inter_eq,inter_empty]) with h|h
  · exact h
  · exact False.elim (disjoint_left.1 hDis hzi (h hz))

/-- Every actual part persists exactly at the next level if the old
whole inverse core is relatively open in the new whole inverse core. -/
theorem actual_old_part {K L:Set ℂ}(P:Parts K)(Q:Parts L)
    {U:Set ℂ}(hU:IsOpen U)(hEq:K=L∩U)(i:Fin P.n):
    ∃!j:Fin Q.n,Q.E j=P.E i:=by
  have hKL:K⊆L:=hEq▸inter_subset_left
  obtain ⟨z,hz⟩:=P.nonempty i
  have hzL:=hKL (P.sub i hz)
  rw[Q.actual_whole_union] at hzL
  obtain ⟨j,hj⟩:=mem_iUnion.1 hzL
  have hSub:P.E i⊆Q.E j:=actual_subset_part Q (P.connected i) ((P.sub i).trans hKL) j hz hj
  have hKc:IsClosed K:=by rw[P.actual_whole_union];exact isClosed_iUnion_of_finite fun i=>(P.compact i).isClosed
  have hQc:IsClosed L:=by rw[Q.actual_whole_union];exact isClosed_iUnion_of_finite fun i=>(Q.compact i).isClosed
  have hSep:Disjoint K (L∩Uᶜ):=by
    rw[hEq];exact disjoint_left.2 fun w hw hw'=>hw'.2 hw.2
  have hCover:Q.E j⊆K∪(L∩Uᶜ):=by
    intro w hw
    have hL:=Q.sub j hw
    by_cases hu:w∈U
    · left;rw[hEq];exact ⟨hL,hu⟩
    · exact Or.inr ⟨hL,hu⟩
  have hQK:Q.E j⊆K:=by
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 (Q.connected j)) K (L∩Uᶜ)
      hKc (hQc.inter hU.isClosed_compl) hCover (by rw[hSep.inter_eq,inter_empty]) with h|h
    · exact h
    · exact False.elim (disjoint_left.1 hSep (P.sub i hz) (h hj))
  have hE:Q.E j=P.E i:=(actual_subset_part P (Q.connected j) hQK i hj hz).antisymm hSub
  refine ⟨j,hE,fun k hk=>?_⟩
  by_contra hn
  exact disjoint_left.1 (Q.disj hn) (hk.symm▸hz) hj

/-- The literal inverse core tower of a proper finite-fiber open map
with forward phase isolation yields a genuine nested finite partition. -/
theorem actual_part_tower {F:ℂ→ℂ}(hF:IsProperMap F)(hFo:IsOpenMap F)
    (hFin:∀y:ℂ,(F⁻¹'{y}).Finite){K:Set ℂ}(P:Parts K)
    (hIso:∃U:Set ℂ,IsOpen U∧K=F⁻¹'K∩U):
    Nonempty (PartTower F K):=by
  have hParts:∀t:ℕ,Nonempty (Parts (core F K t)):=by
    intro t
    induction t with
    |zero=>simpa[core] using (show Nonempty (Parts K) from ⟨P⟩)
    |succ t ih=>
      obtain ⟨Q⟩:=ih
      have hN:=actual_inverse_partition hF hFo hFin Q
      have hE:core F K (t+1)=F⁻¹'core F K t:=by rw[core,core,iterate_succ,preimage_comp]
      rwa[←hE] at hN
  let Q(t:ℕ):Parts (core F K t):=(hParts t).some
  have hOld(t:ℕ)(i:Fin (Q t).n):∃! j : Fin (Q (t+1)).n, (Q (t+1)).E j = (Q t).E i:=by
    obtain ⟨V,hV,hEq⟩:=actual_core_relative_open hF.continuous hIso t
    exact actual_old_part (Q t) (Q (t+1)) hV hEq i
  refine ⟨⟨Q,fun t i=>(hOld t i).exists.choose,fun t i=>(hOld t i).exists.choose_spec⟩⟩

end GeneralMultibrot.ActualPrimitivePartTowerExistence
