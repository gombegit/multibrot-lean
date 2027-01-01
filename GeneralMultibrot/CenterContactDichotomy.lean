module
public import GeneralMultibrot.CenterContactClassification

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.CenterContactDynamics

namespace GeneralMultibrot.CenterContactDichotomy

/-- Every actual center is closure-disjoint (primitive), or its
critical phase shares a physical boundary point with another phase. -/
theorem center_phase_dichotomy {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) :
    (∀ i<p,∀ j<p,i≠j→Disjoint (closure (phaseFatou d c i)) (closure (phaseFatou d c j))) ∨
      (phaseContacts d c p 0).Nonempty := by
  classical
  by_cases h : (phaseContacts d c p 0).Nonempty
  · exact Or.inr h
  · left
    have h0 : phaseContacts d c p 0=∅ := Set.not_nonempty_iff_eq_empty.1 h
    have hempty (i : ℕ) : phaseContacts d c p i=∅ := by
      have he := phase_contacts_ncard_constant hd hc i
      rw [h0,Set.ncard_empty] at he
      exact (Set.ncard_eq_zero (phaseContacts_finite hd hc i)).1 he
    intro i hi j hj hij
    apply Set.disjoint_left.2
    intro z hz hz'
    have hC : z∈phaseContacts d c p i :=
      ⟨hz,j,hj,center_actual_phase_distinct hd hc hj hi hij.symm,hz'⟩
    rw [hempty i] at hC
    exact hC

end GeneralMultibrot.CenterContactDichotomy
