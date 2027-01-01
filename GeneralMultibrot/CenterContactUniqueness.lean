module

public import GeneralMultibrot.CenterContactDynamics
public import GeneralMultibrot.CenterPhaseIncidenceGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterPhaseIncidenceGraph
open scoped BigOperators

namespace GeneralMultibrot.CenterContactUniqueness

set_option maxHeartbeats 2000000

/-- A nonempty finite acyclic simple graph cannot have every degree
at least two, by the checked forest edge bound and handshaking lemma. -/
theorem acyclic_exists_degree_le_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    ∃ v : V,G.degree v≤1 := by
  classical
  by_contra! h
  have hle : ∑ v : V,2≤∑ v : V,G.degree v := by
    gcongr with v
    exact h v
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hbound := hG.ncard_edgeSet_add_one_le_card
  rw [← Set.fintypeCard_eq_ncard,← G.edgeFinset_card,Nat.card_eq_fintype_card] at hbound
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hle
  omega

/-- Every actual critical-cycle Fatou phase has at most ONE physical
contact mark with the other phases. Finitely many actual contacts are
permuted bijectively by the polynomial around the critical cycle. A
putative phase with two contacts forces every phase vertex to have
degree ≥2, while every contact vertex has ≥2 incident phases. This
contradicts the actual no-cycle incidence graph. Thus the restriction
is independent of the number d−1 of fixed internal angles. -/
theorem actual_center_phase_contacts_subsingleton {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) (i : ℕ) : (phaseContacts d c p i).Subsingleton := by
  classical
  by_contra! hnon
  have hnon' : (phaseContacts d c p i).Nontrivial := hnon
  have hcard : 1<(phaseContacts d c p i).ncard :=
    Set.one_lt_ncard_iff_nontrivial_and_finite.2 ⟨hnon',phaseContacts_finite hd hc i⟩
  have hAll : ∀ j : ℕ,(phaseContacts d c p j).Nontrivial := by
    intro j
    apply (Set.one_lt_ncard_iff_nontrivial_and_finite.1 ?_).1
    rw [phase_contacts_ncard_constant hd hc j,← phase_contacts_ncard_constant hd hc i]
    exact hcard
  let A := ⋃ j : Fin p,phaseContacts d c p j
  have hAf : A.Finite := Set.finite_iUnion fun j : Fin p=>phaseContacts_finite hd hc j
  letI : Fintype A := hAf.fintype
  letI : Nonempty (Fin p⊕A) := ⟨Sum.inl ⟨0,hc.periodic.1⟩⟩
  let G := phaseContactGraph d p c A
  letI : DecidableRel G.Adj := Classical.decRel _
  have hacyc : G.IsAcyclic := actual_phase_contact_graph_acyclic hd hc A
  obtain ⟨v,hv⟩ := acyclic_exists_degree_le_one G hacyc
  cases v with
  | inl j=>
    obtain ⟨x,hx,y,hy,hxy⟩ := hAll j
    have hxA : x∈A := mem_iUnion.2 ⟨j,hx⟩
    have hyA : y∈A := mem_iUnion.2 ⟨j,hy⟩
    have hN : (G.neighborSet (Sum.inl j)).Nontrivial := by
      refine ⟨Sum.inr (⟨x,hxA⟩ : A),?_,Sum.inr (⟨y,hyA⟩ : A),?_,?_⟩
      · exact hx.1
      · exact hy.1
      · intro he
        exact hxy (congrArg Subtype.val (Sum.inr.inj he))
    have hdeg : 1<G.degree (Sum.inl j) := by
      rw [←G.ncard_neighborSet]
      exact Set.one_lt_ncard_iff_nontrivial.2 hN
    exact not_lt_of_ge hv hdeg
  | inr q=>
    obtain ⟨j,hqj⟩ := mem_iUnion.1 q.property
    obtain ⟨hqi,k,hk,hne,hqk⟩ := hqj
    let l : Fin p := ⟨k,hk⟩
    have hjl : j≠l := by
      intro he
      exact hne (by have h' := congrArg Fin.val he; change (j:ℕ)=k at h'; rwa [←h'])
    have hN : (G.neighborSet (Sum.inr q)).Nontrivial := by
      refine ⟨Sum.inl j,?_,Sum.inl l,?_,?_⟩
      · exact hqi
      · exact hqk
      · intro he; exact hjl (Sum.inl.inj he)
    have hdeg : 1<G.degree (Sum.inr q) := by
      rw [←G.ncard_neighborSet]
      exact Set.one_lt_ncard_iff_nontrivial.2 hN
    exact not_lt_of_ge hv hdeg

end GeneralMultibrot.CenterContactUniqueness
