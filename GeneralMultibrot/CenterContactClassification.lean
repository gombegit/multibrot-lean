module

public import GeneralMultibrot.CenterContactUniqueness
public import GeneralMultibrot.CenterExponentialExpansion
public import GeneralMultibrot.LevinUniqueCycle

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactUniqueness
open GeneralMultibrot.CenterDynamicalLC GeneralMultibrot.CenterUniformExpansion
open GeneralMultibrot.CenterPhaseContact GeneralMultibrot.FatouComponentCover

namespace GeneralMultibrot.CenterContactClassification

set_option maxHeartbeats 2000000

/-- A true contact parameter of two distinct physical Fatou phases
lies on the actual Julia frontier, not in another hidden component
of the filled interior. -/
theorem actual_phase_contact_frontier {d p : ℕ} (hd : 2≤d) {c q : ℂ}
    (hc : IsCenter d c p) {i : ℕ} (hq : q∈phaseContacts d c p i) :
    q∈frontier (filledJuliaSet d c) := by
  obtain ⟨hqi,j,hj,hne,hqj⟩ := hq
  let U := phaseFatou d c i
  let V := phaseFatou d c j
  have hK : closure U⊆filledJuliaSet d c :=
    closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c)
  refine ⟨subset_closure (hK hqi),?_⟩
  intro hqInt
  let W := fatouComponent d c q
  have hWo := fatouComponent_isOpen d c q
  have hqW : q∈W := mem_connectedComponentIn hqInt
  obtain ⟨u,huW,huU⟩ := mem_closure_iff_nhds.1 hqi W (hWo.mem_nhds hqW)
  obtain ⟨v,hvW,hvV⟩ := mem_closure_iff_nhds.1 hqj W (hWo.mem_nhds hqW)
  have heU : U=W := (connectedComponentIn_eq huU).trans (connectedComponentIn_eq huW).symm
  have heV : V=W := (connectedComponentIn_eq hvV).trans (connectedComponentIn_eq hvW).symm
  exact hne (heV.trans heU.symm)

/-- Periodic Julia points at actual centers are repelling, from
the already verified uniform expansion on the genuine Julia frontier. -/
theorem center_periodic_julia_repelling {d p g : ℕ} (hd : 2≤d) {c q : ℂ}
    (hc : IsCenter d c p) (hqJ : q∈frontier (filledJuliaSet d c))
    (hg : ExactPeriodicPoint d c q g) :
    1<‖cycleMultiplier d c q g‖ := by
  obtain ⟨hFin,hPO,hMc⟩ := center_finite_interiority hd hc
  have hμ0 : cycleMultiplier d c q g≠0 := by
    intro h
    obtain ⟨i,hi,hzero⟩ := (cycleMultiplier_eq_zero_iff hd c q g).1 h
    have hJ : orbitPoint d c q i∈frontier (filledJuliaSet d c) := by
      change q∈(criticalIter d c)^[i] ⁻¹' frontier (filledJuliaSet d c)
      rwa [iterate_preimage_frontier hd c]
    rw [hzero] at hJ
    exact hJ.2 (hPO 0)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (uniform_julia_expand hd c hFin (fun j _=>hPO j) (by norm_num : 0<(1:ℝ)))
  let k := N+1
  have hgn : N≤g*k := by
    have h := Nat.le_mul_of_pos_left k hg.1
    exact (show N≤k by dsimp [k]; omega).trans h
  have hi := hN (g*k) hgn q hqJ
  rw [deriv_iterate_eq_cycleMultiplier,cycleMultiplier_multiple hg.periodic,norm_pow] at hi
  by_contra! hμ
  have hpos : 0<‖cycleMultiplier d c q g‖^k := pow_pos (norm_pos_iff.2 hμ0) _
  have hpw : ‖cycleMultiplier d c q g‖^k≤1 := pow_le_one₀ (norm_nonneg _) hμ
  exact (not_lt_of_ge ((one_le_inv₀ hpos).2 hpw)) hi

/-- In the contact case the entire actual finite phase-contact system
is one smaller repelling orbit. Two different phases have the same
physical contact exactly when their indices are congruent modulo
the actual period of that dividing point. No abstract tuning model is
used to classify the actual contacts. -/
theorem actual_center_contact_classification {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) (hContact : (phaseContacts d c p 0).Nonempty) :
    ∃ (q : ℂ) (g : ℕ),ExactPeriodicPoint d c q g ∧ g<p ∧ g∣p ∧
      1<‖cycleMultiplier d c q g‖ ∧
      (∀ i,phaseContacts d c p i={orbitPoint d c q i}) ∧
      ∀ i j : ℕ,i<p→j<p→i≠j→
        ((closure (phaseFatou d c i)∩closure (phaseFatou d c j)).Nonempty ↔ i%g=j%g) := by
  obtain ⟨q,hq⟩ := hContact
  have hQ0 : phaseContacts d c p 0={q} := eq_singleton_iff_unique_mem.2
    ⟨hq,fun z hz=>actual_center_phase_contacts_subsingleton hd hc 0 hz hq⟩
  have hQ : ∀ i,phaseContacts d c p i={orbitPoint d c q i} := by
    intro i
    induction i with
    | zero=>simpa using hQ0
    | succ i ih=>
      have he := (phase_contacts_step_bijective hd hc i).image_eq
      rw [ih,image_singleton] at he
      rw [← he]
      congr 1
      exact (orbitPoint_succ d c q i).symm
  have hpFix := phase_contact_periodic hd hc hq
  let g := Function.minimalPeriod (criticalIter d c) q
  have hfp : Function.IsPeriodicPt (criticalIter d c) p q := hpFix
  have hg : ExactPeriodicPoint d c q g := ⟨hfp.minimalPeriod_pos hc.periodic.1,rfl⟩
  have hgp : g∣p := hfp.minimalPeriod_dvd
  have hsmall : g<p := by
    obtain ⟨hq0,j,hj,hne,hqj⟩ := hq
    have hp0 := hc.periodic.1
    have hj0 : 0<j := by
      by_contra! h
      have h' : j=0 := by omega
      subst j
      exact hne rfl
    have hqjContact : q∈phaseContacts d c p j := ⟨hqj,0,hp0,hne.symm,hq0⟩
    have he : q=orbitPoint d c q j := mem_singleton_iff.1 (hQ j ▸ hqjContact)
    have hjper : Function.IsPeriodicPt (criticalIter d c) j q := he.symm
    exact (hjper.minimalPeriod_le hj0).trans_lt hj
  have hJ := actual_phase_contact_frontier hd hc hq
  refine ⟨q,g,hg,hsmall,hgp,center_periodic_julia_repelling hd hc hJ hg,hQ,?_⟩
  intro i j hi hj hij
  have hne := GeneralMultibrot.CenterPhaseJordan.center_actual_phase_distinct hd hc hi hj hij
  have hmod : orbitPoint d c q i=orbitPoint d c q j↔i%g=j%g := by
    change (criticalIter d c)^[i] q=(criticalIter d c)^[j] q↔i%g=j%g
    rw [← Function.iterate_mod_minimalPeriod_eq (n:=i),
      ← Function.iterate_mod_minimalPeriod_eq (n:=j)]
    exact Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (Nat.mod_lt _ hg.1) (Nat.mod_lt _ hg.1)
  constructor
  · rintro ⟨r,hri,hrj⟩
    have hriC : r∈phaseContacts d c p i := ⟨hri,j,hj,hne.symm,hrj⟩
    have hrjC : r∈phaseContacts d c p j := ⟨hrj,i,hi,hne,hri⟩
    have hiq := mem_singleton_iff.1 (hQ i ▸ hriC)
    have hjq := mem_singleton_iff.1 (hQ j ▸ hrjC)
    exact hmod.1 (hiq.symm.trans hjq)
  · intro h
    have he := hmod.2 h
    have hiC : orbitPoint d c q i∈phaseContacts d c p i := (hQ i).symm ▸ mem_singleton _
    have hjC : orbitPoint d c q j∈phaseContacts d c p j := (hQ j).symm ▸ mem_singleton _
    exact ⟨orbitPoint d c q i,hiC.1,he.symm ▸ hjC.1⟩

end GeneralMultibrot.CenterContactClassification
