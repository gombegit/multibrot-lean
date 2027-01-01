/- Convert the actual coherent finite inverse complement maps to the
literal finite-component marked tower required by the Kahn construction.
Exact compact labels and inverse EndTo are not postulated; they follow
from the genuine collapse-end correspondence at every level.
Reconstructed proof draft, current kernel validation pending. -/
module
public import GeneralMultibrot.ActualPrimitiveCompactEndEquiv
public import GeneralMultibrot.ActualPrimitiveCompactEndUniqueness
public import GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open Function hiding extend
open scoped Classical
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveFiniteCollapse GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveCoherentRootStep GeneralMultibrot.ActualPrimitiveCoherentMarkTower
open GeneralMultibrot.ActualPrimitiveCompactEndEquiv GeneralMultibrot.ActualPrimitiveBoundedMarkTower
open GeneralMultibrot.ActualPrimitivePuncturedPlaneEnds
namespace GeneralMultibrot.ActualPrimitiveCoherentMarkedParts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

theorem actual_pre_compl_eq_lev (P:ℂ→ℂ)(K:Set ℂ)(n:ℕ):
    pre P Kᶜ n=lev P K n:=by
  rw[actual_pre_eq]
  rfl

theorem actual_total_extend {U V:Set ℂ}(H:↥U≃ₜ↥V):totalHomeo H=extend H:=rfl

theorem actual_end_congr_parts {C L:Set ℂ}(P:Parts C)(i:Fin P.n){f g:ℂ→ℂ}
    (h:EndTo (P.E i) L f)(he:EqOn f g Cᶜ):EndTo (P.E i) L g:=by
  intro V hV hL
  obtain ⟨U,hU,hKU,hF⟩:=h V hV hL
  let A:Set ℂ:=⋃j:{j:Fin P.n//j≠i},P.E j.val
  have hA:IsClosed A:=isClosed_iUnion_of_finite fun j=>(P.compact j.val).isClosed
  refine ⟨U∩Aᶜ,hU.inter hA.isOpen_compl,?_,?_⟩
  · intro z hz
    refine ⟨hKU hz,?_⟩
    intro hm
    obtain ⟨j,hj⟩:=mem_iUnion.1 hm
    exact disjoint_left.1 (P.disj j.property) hj hz
  · intro z hz
    have hzX:z∈Cᶜ:=by
      intro hm
      have hh:=Eq.mp (congrArg (fun S:Set ℂ=>z∈S) P.actual_whole_union) hm
      obtain ⟨j,hj⟩:=mem_iUnion.1 hh
      by_cases h:j=i
      · exact hz.2 (h▸hj)
      · exact hz.1.2 (mem_iUnion.2 ⟨⟨j,h⟩,hj⟩)
    rw[←he hzX]
    exact hF ⟨hz.1.1,hz.2⟩

/-- The finite marks follow from actual proper inverse dynamics and a
coherent base marking, as soon as the genuine compact component
partitions and their actual proper collapses have been constructed. -/
theorem actual_marked_parts_of_coherent {d:ℕ}{F G:ℂ→ℂ}{K L:Set ℂ}
    (hF:IsProperMap F)(hG:IsProperMap G)
    (P:PartTower F K)(Q:PartTower G L)
    (cP:∀t,CollapseData (P.P t).E)(cQ:∀t,CollapseData (Q.P t).E)
    (T:Tower d F G Kᶜ Lᶜ)(h0:BoundedOn (extend (T.H 0)) Kᶜ)
    (h0':BoundedOn (extend (T.H 0).symm) Lᶜ):
    ∃M:MarkedParts F G K L P Q,
      (∀t z,z∈lev F K t→M.h t z=extend (T.H t) z)∧
      (∀t z,z∈lev G L t→M.k t z=extend (T.H t).symm z):=by
  let X:=fun t=>lev F K t
  let Y:=fun t=>lev G L t
  have hPX(t:ℕ):pre F Kᶜ t=X t:=actual_pre_compl_eq_lev F K t
  have hQY(t:ℕ):pre G Lᶜ t=Y t:=actual_pre_compl_eq_lev G L t
  let H(t:ℕ):↥(X t)≃ₜ↥(Y t):=
    ((Homeomorph.setCongr (hPX t).symm).trans (T.H t)).trans (Homeomorph.setCongr (hQY t))
  have hHt(t:ℕ)(z:ℂ)(hz:z∈X t):extend (H t) z=extend (T.H t) z:=by
    rw[extend_at (H t) hz,extend_at (T.H t) ((hPX t).symm▸hz)]
    rfl
  have hH't(t:ℕ)(z:ℂ)(hz:z∈Y t):extend (H t).symm z=extend (T.H t).symm z:=by
    rw[extend_at (H t).symm hz,extend_at (T.H t).symm ((hQY t).symm▸hz)]
    rfl
  have hB:=actual_bounded_tower hF hG T h0 h0'
  have hX(t:ℕ):X t=(⋃i,(P.P t).E i)ᶜ:=
    congrArg compl (P.P t).actual_whole_union
  have hY(t:ℕ):Y t=(⋃i,(Q.P t).E i)ᶜ:=
    congrArg compl (Q.P t).actual_whole_union
  have hEnds(t:ℕ):∃e:Fin (P.P t).n≃Fin (Q.P t).n,
      (∀i,EndTo ((P.P t).E i) ((Q.P t).E (e i)) (extend (H t)))∧
      (∀j,EndTo ((Q.P t).E j) ((P.P t).E (e.symm j)) (extend (H t).symm)):=by
    let A:=P.P t
    let B:=Q.P t
    let E:↥((⋃i,A.E i)ᶜ)≃ₜ↥((⋃i,B.E i)ᶜ):=
      ((Homeomorph.setCongr (hX t).symm).trans (H t)).trans (Homeomorph.setCongr (hY t))
    have hEq(z:ℂ)(hz:z∈X t):extend (H t) z=extend E z:=by
      rw[extend_at (H t) hz,extend_at E ((hX t)▸hz)]
      rfl
    have hEq'(z:ℂ)(hz:z∈Y t):extend (H t).symm z=extend E.symm z:=by
      rw[extend_at (H t).symm hz,extend_at E.symm ((hY t)▸hz)]
      rfl
    have hE:BoundedOn (extend E) (⋃i,A.E i)ᶜ:=by
      intro R
      obtain ⟨S,hS⟩:=(hB t).1 R
      refine ⟨S,?_⟩
      intro z hz he
      have hzX:z∈X t:=(hX t).symm▸hz
      rw[←hEq z hzX,hHt t z hzX]
      exact hS _ ((hPX t).symm▸hzX) he
    have hE':BoundedOn (extend E.symm) (⋃i,B.E i)ᶜ:=by
      intro R
      obtain ⟨S,hS⟩:=(hB t).2 R
      refine ⟨S,?_⟩
      intro z hz he
      have hzY:z∈Y t:=(hY t).symm▸hz
      rw[←hEq' z hzY,hH't t z hzY]
      exact hS _ ((hQY t).symm▸hzY) he
    obtain ⟨e,he,he'⟩:=actual_compact_end_equiv (cP t) (cQ t)
      A.compact B.compact A.nonempty B.nonempty A.disj B.disj E hE hE'
    refine ⟨e,fun i=>?_,fun j=>?_⟩
    · exact actual_end_congr_parts A i (he i) (fun z hz=>(hEq z hz).symm)
    · exact actual_end_congr_parts B j (he' j) (fun z hz=>(hEq' z hz).symm)
  choose e he he' using hEnds
  let M:MarkedParts F G K L P Q:=
    {e:=e
     H:=H
     endF:=fun t i=>by rw[actual_total_extend];exact he t i
     endB:=fun t j=>by rw[actual_total_extend];exact he' t j
     stepF:=fun t z hz=>by
       have hz':z∈pre F Kᶜ (t+1):=(hPX (t+1)).symm▸hz
       have hzF:F z∈X t:=(hPX t)▸hz'
       rw[actual_total_extend,actual_total_extend,hHt t _ hzF,hHt (t+1) z hz]
       exact (T.sq t z hz').symm}
  exact ⟨M,fun t z hz=>by rw[MarkedParts.h,actual_total_extend];exact hHt t z hz,
    fun t z hz=>by rw[MarkedParts.k,actual_total_extend];exact hH't t z hz⟩

end GeneralMultibrot.ActualPrimitiveCoherentMarkedParts
