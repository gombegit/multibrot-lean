/- Recovery reconstruction: arbitrarily smaller true marked ends
control the full uniform homotopy on the already chosen source
class. No reselecting the class or independently assigned end. -/
module
public import GeneralMultibrot.ActualALUpperProperSegments
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical unitInterval
open GeneralMultibrot.ActualALUpperProperSegments
open GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualALNestedProperEnds
variable {X ι:Type}[TopologicalSpace X](E e:MarkedEnds X ι)
variable (hSub:∀i,e.near i⊆E.near i)
include hSub
theorem actual_uniform_nested_low {F:unitInterval×ActualALUpperProperSegments.J→X}(hF:IsProperMap F)
    (j:Option ι)(hInit:∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→F (0,t)∈E.near j):
    ∃r>0,∀s:unitInterval,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→F (s,t)∈e.near j:=by
  obtain ⟨r,hr,hR⟩:=proper_uniform_low E.near E.openNear E.disj E.compact E.exhaust hF j hInit
  obtain ⟨v,hv,hV⟩:=proper_avoids_core hF e.compact
  refine ⟨min r v,lt_min hr hv,fun s t ht=>?_⟩
  have hE:=hR s t (ht.trans_le (min_le_left _ _))
  obtain ⟨j',hj'⟩:=mem_iUnion.1 (e.exhaust (hV s t (Or.inl (ht.trans_le (min_le_right _ _)))))
  have he:j'=j:=by
    by_contra hn
    exact disjoint_left.1 (E.disj hn) (hSub _ hj') hE
  exact he ▸ hj'
theorem actual_uniform_nested_high {F:unitInterval×ActualALUpperProperSegments.J→X}(hF:IsProperMap F)
    (j:Option ι)(hInit:∃r>0,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→F (0,t)∈E.near j):
    ∃r>0,∀s:unitInterval,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→F (s,t)∈e.near j:=by
  obtain ⟨r,hr,hR⟩:=proper_uniform_high E.near E.openNear E.disj E.compact E.exhaust hF j hInit
  obtain ⟨v,hv,hV⟩:=proper_avoids_core hF e.compact
  refine ⟨min r v,lt_min hr hv,fun s t ht=>?_⟩
  have hE:=hR s t (by linarith[min_le_left r v])
  obtain ⟨j',hj'⟩:=mem_iUnion.1 (e.exhaust (hV s t (Or.inr (by linarith[min_le_right r v]))))
  have he:j'=j:=by
    by_contra hn
    exact disjoint_left.1 (E.disj hn) (hSub _ hj') hE
  exact he ▸ hj'
end GeneralMultibrot.ActualALNestedProperEnds
