/- Exact approach to compact ends under actual finite collapse. This
uses neighborhood control from properness, not end accessibility.
Restored proof draft, fresh kernel validation pending. -/
module
public import GeneralMultibrot.ActualPrimitiveCollapseData
public import GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical
open GeneralMultibrot.ActualPrimitiveFiniteCollapse
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
namespace GeneralMultibrot.ActualPrimitiveFiniteCollapseEnds
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000
variable {n:ℕ}{E:Fin n→Set ℂ}(D:CollapseData E)
variable (hNon:∀i,(E i).Nonempty)(hDis:Pairwise (Disjoint on E))
variable (hC:∀i,IsCompact (E i))

include hC in
theorem actual_collapse_forward_end (i:Fin n):
    EndTo (E i) {D.pt hNon i} (totalHomeo (D.exteriorHomeo hNon hDis)):=by
  intro V hV hSub
  let B:=⋃j:{j:Fin n//j≠i},E j.val
  have hB:IsClosed B:=isClosed_iUnion_of_finite fun j=>(hC j.val).isClosed
  let W:=D.map⁻¹'V∩Bᶜ
  refine ⟨W,(hV.preimage D.proper.continuous).inter hB.isOpen_compl,?_,?_⟩
  · intro z hz
    refine ⟨?_,?_⟩
    · rw[mem_preimage,D.map_eq_pt hNon i hz]
      exact hSub (mem_singleton _)
    · intro hzB
      obtain ⟨j,hj⟩:=mem_iUnion.1 hzB
      exact disjoint_left.1 (hDis j.property) hj hz
  · intro z hz
    have hzX:z∈(⋃i,E i)ᶜ:=by
      intro h
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      by_cases he:j=i
      · exact hz.2 (he▸hj)
      · exact hz.1.2 (mem_iUnion.2 ⟨⟨j,he⟩,hj⟩)
    rw[totalHomeo_apply _ hzX]
    exact hz.1.1

theorem actual_collapse_inverse_end (i:Fin n):
    EndTo {D.pt hNon i} (E i) (totalHomeo (D.exteriorHomeo hNon hDis).symm):=by
  intro V hV hKV
  let B:=⋃j:{j:Fin n//j≠i},{D.pt hNon j.val}
  have hB:IsClosed B:=isClosed_iUnion_of_finite fun _=>isClosed_singleton
  let W:=(D.map ''Vᶜ)ᶜ∩Bᶜ
  refine ⟨W,(D.proper.isClosedMap _ hV.isClosed_compl).isOpen_compl.inter hB.isOpen_compl,?_,?_⟩
  · intro z hz
    have he:z=D.pt hNon i:=hz
    subst z
    refine ⟨?_,?_⟩
    · rintro ⟨x,hx,he⟩
      exact hx (hKV (by rw[←D.preimage_pt hNon hDis i];exact he))
    · intro h
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      exact j.property ((D.pt_injective hNon hDis) (mem_singleton_iff.1 hj)).symm
  · intro z hz
    have hzY:z∈(range (D.pt hNon))ᶜ:=by
      rintro ⟨j,hj⟩
      by_cases he:j=i
      · exact hz.2 ((he▸hj).symm)
      · exact hz.1.2 (mem_iUnion.2 ⟨⟨j,he⟩,hj.symm⟩)
    rw[totalHomeo_apply _ hzY]
    let x:↥((⋃i,E i)ᶜ):=(D.exteriorHomeo hNon hDis).symm ⟨z,hzY⟩
    change (x:ℂ)∈V
    by_contra hn
    have hx:D.map x=z:=by
      exact congrArg Subtype.val ((D.exteriorHomeo hNon hDis).apply_symm_apply ⟨z,hzY⟩)
    exact hz.1.1 ⟨x,hn,hx⟩
end GeneralMultibrot.ActualPrimitiveFiniteCollapseEnds
