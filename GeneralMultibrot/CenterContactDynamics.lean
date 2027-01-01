module

public import GeneralMultibrot.CenterPhaseContact
public import GeneralMultibrot.CenterDynamicalLC
public import Mathlib.Data.Set.Card

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPhaseContact GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterDynamicalLC GeneralMultibrot.FatouComponentCover

namespace GeneralMultibrot.CenterContactDynamics

set_option maxHeartbeats 2000000

noncomputable def phaseFatou (d : ℕ) (c : ℂ) (i : ℕ) : Set ℂ :=
  fatouComponent d c ((criticalIter d c)^[i] 0)

def phaseContacts (d : ℕ) (c : ℂ) (p i : ℕ) : Set ℂ :=
  {q | q∈closure (phaseFatou d c i) ∧
    ∃ j<p,phaseFatou d c j≠phaseFatou d c i ∧ q∈closure (phaseFatou d c j)}

theorem center_orbit_mod {d p : ℕ} {c : ℂ} (hc : IsCenter d c p) (i : ℕ) :
    orbitPoint d c 0 i=orbitPoint d c 0 (i%p) := by
  have hf : orbitPoint d c 0 p=0 := hc.periodic.2
  have hF : ∀ k : ℕ,orbitPoint d c 0 (p*k)=0 := by
    intro k
    unfold orbitPoint
    rw [iterate_mul]
    exact Function.iterate_fixed hf k
  nth_rw 1 [← Nat.mod_add_div i p]
  rw [orbitPoint_add,hF]

theorem phase_mod {d p : ℕ} {c : ℂ} (hc : IsCenter d c p) (i : ℕ) :
    phaseFatou d c i=phaseFatou d c (i%p) := by
  unfold phaseFatou
  rw [show (criticalIter d c)^[i] 0=(criticalIter d c)^[i%p] 0 from center_orbit_mod hc i]

theorem phase_add_period {d p : ℕ} {c : ℂ} (hc : IsCenter d c p) (i : ℕ) :
    phaseFatou d c (i+p)=phaseFatou d c i := by
  unfold phaseFatou
  change fatouComponent d c (orbitPoint d c 0 (i+p))=fatouComponent d c (orbitPoint d c 0 i)
  rw [orbitPoint_add,hc.periodic.2]

theorem center_phase_chart_any {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p) (i : ℕ) :
    Nonempty (ClosedPhaseChart (phaseFatou d c i) ((criticalIter d c)^[i] 0)) := by
  have h := actual_center_all_phase_charts hd hc (i%p) (Nat.mod_lt i hc.periodic.1)
  change Nonempty (ClosedPhaseChart (phaseFatou d c (i%p)) ((criticalIter d c)^[i%p] 0)) at h
  rw [← phase_mod hc i,← show (criticalIter d c)^[i] 0=(criticalIter d c)^[i%p] 0 from center_orbit_mod hc i] at h
  exact h

theorem phase_iterate_image {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p) (i k : ℕ) :
    (criticalIter d c)^[k] '' phaseFatou d c i=phaseFatou d c (i+k) := by
  have hI : (criticalIter d c)^[i] 0∈interior (filledJuliaSet d c) := (center_finite_interiority hd hc).2.1 i
  have h := iterate_image_fatouComponent hd hI k
  have he : (criticalIter d c)^[k] ((criticalIter d c)^[i] 0)=(criticalIter d c)^[i+k] 0 := by
    rw [← iterate_add_apply,Nat.add_comm]
  unfold phaseFatou
  rw [h,he]

theorem phase_iterate_closure_image {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p) (i k : ℕ) :
    (criticalIter d c)^[k] '' closure (phaseFatou d c i)=closure (phaseFatou d c (i+k)) := by
  have hF := (GeneralMultibrot.LittleCycleDynamics.iterate_holo d c k).continuous
  have hU : closure (phaseFatou d c i)⊆filledJuliaSet d c :=
    closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c)
  have hUc := (isCompact_filledJuliaSet hd c).of_isClosed_subset isClosed_closure hU
  have hClosed := (hUc.image hF).isClosed
  have hEq := phase_iterate_image hd hc i k
  refine Subset.antisymm ?_ ?_
  · rw [←hEq]
    exact image_closure_subset_closure_image hF
  · rw [←hEq]
    exact closure_minimal (image_mono subset_closure) hClosed

theorem phase_shift_injective {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p)
    {i j : ℕ} (k : ℕ) :
    phaseFatou d c (i+k)=phaseFatou d c (j+k) → phaseFatou d c i=phaseFatou d c j := by
  induction k with
  | zero=>simpa
  | succ k ih=>
    intro h
    apply ih
    have h' := congrArg (fun U : Set ℂ=>(criticalIter d c)^[p-1] '' U) h
    rw [phase_iterate_image hd hc,phase_iterate_image hd hc] at h'
    rw [show i+(k+1)+(p-1)=(i+k)+p by have := hc.periodic.1; omega,
      show j+(k+1)+(p-1)=(j+k)+p by have := hc.periodic.1; omega,
      phase_add_period hc,phase_add_period hc] at h'
    exact h'

theorem phaseContacts_add_period {d p : ℕ} {c : ℂ} (hc : IsCenter d c p) (i : ℕ) :
    phaseContacts d c p (i+p)=phaseContacts d c p i := by
  unfold phaseContacts
  rw [phase_add_period hc]

theorem phaseContacts_finite {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p) (i : ℕ) :
    (phaseContacts d c p i).Finite := by
  let J := {j : Fin p // phaseFatou d c j≠phaseFatou d c i}
  have hEq : phaseContacts d c p i=⋃ j : J,closure (phaseFatou d c j)∩closure (phaseFatou d c i) := by
    ext q;constructor
    · rintro ⟨hqi,j,hj,hne,hqj⟩
      exact mem_iUnion.2 ⟨⟨⟨j,hj⟩,hne⟩,hqj,hqi⟩
    · intro h
      obtain ⟨j,hqj,hqi⟩ := mem_iUnion.1 h
      exact ⟨hqi,j.val,j.val.isLt,j.property,hqj⟩
  rw [hEq]
  apply Set.finite_iUnion
  intro j
  obtain ⟨A⟩ := center_phase_chart_any hd hc j.val
  obtain ⟨B⟩ := center_phase_chart_any hd hc i
  exact (actual_distinct_closed_fatou_contact hd A B j.property).finite

theorem phaseContacts_forward {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p)
    {i : ℕ} (k : ℕ) :
    MapsTo ((criticalIter d c)^[k]) (phaseContacts d c p i) (phaseContacts d c p (i+k)) := by
  rintro q ⟨hqi,j,hj,hne,hqj⟩
  have h1 : (criticalIter d c)^[k] q∈closure (phaseFatou d c (i+k)) := by
    rw [← phase_iterate_closure_image hd hc]
    exact mem_image_of_mem _ hqi
  have h2 : (criticalIter d c)^[k] q∈closure (phaseFatou d c (j+k)) := by
    rw [← phase_iterate_closure_image hd hc]
    exact mem_image_of_mem _ hqj
  refine ⟨h1,(j+k)%p,Nat.mod_lt _ hc.periodic.1,?_,?_⟩
  · rw [←phase_mod hc (j+k)]
    exact fun he=>hne (phase_shift_injective hd hc k he)
  · rwa [←phase_mod hc (j+k)]

/-- Every true interphase contact point is fixed by the actual full
critical-cycle period. No independent coincidence of contact marks
under iteration is assumed. -/
theorem phase_contact_periodic {d p : ℕ} (hd : 2≤d) {c q : ℂ} (hc : IsCenter d c p)
    {i : ℕ} (hq : q∈phaseContacts d c p i) :
    (criticalIter d c)^[p] q=q := by
  obtain ⟨hqi,j,hj,hne,hqj⟩ := hq
  obtain ⟨A⟩ := center_phase_chart_any hd hc j
  obtain ⟨B⟩ := center_phase_chart_any hd hc i
  have hsub := actual_distinct_closed_fatou_contact hd A B hne
  have h1 : (criticalIter d c)^[p] q∈closure (phaseFatou d c i) := by
    rw [← phase_add_period hc i,←phase_iterate_closure_image hd hc]
    exact mem_image_of_mem _ hqi
  have h2 : (criticalIter d c)^[p] q∈closure (phaseFatou d c j) := by
    rw [← phase_add_period hc j,←phase_iterate_closure_image hd hc]
    exact mem_image_of_mem _ hqj
  exact hsub ⟨h2,h1⟩ ⟨hqj,hqi⟩

/-- The actual polynomial cyclically permutes the finite physical
contact set at each orbit phase, and these contact sets have equal
cardinality. This is the dynamical input to forest edge counting. -/
theorem phase_contacts_step_bijective {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p)
    (i : ℕ) : Set.BijOn (criticalIter d c) (phaseContacts d c p i) (phaseContacts d c p (i+1)) := by
  have hp := hc.periodic.1
  refine ⟨by simpa using phaseContacts_forward hd hc (i:=i) 1,?_,?_⟩
  · intro u hu v hv he
    have h := congrArg ((criticalIter d c)^[p-1]) he
    have hu' := phase_contact_periodic hd hc hu
    have hv' := phase_contact_periodic hd hc hv
    have hcalc (w : ℂ) : (criticalIter d c)^[p-1] (criticalIter d c w)=(criticalIter d c)^[p] w := by
      rw [← Function.iterate_succ_apply,show (p-1).succ=p by omega]
    rw [hcalc u,hcalc v,hu',hv'] at h
    exact h
  · intro w hw
    let q := (criticalIter d c)^[p-1] w
    have hq := phaseContacts_forward hd hc (i:=i+1) (p-1) hw
    have hidx : i+1+(p-1)=i+p := by omega
    rw [hidx,phaseContacts_add_period hc i] at hq
    refine ⟨q,hq,?_⟩
    change criticalIter d c (orbitPoint d c w (p-1))=w
    rw [criticalIter,← orbitPoint_succ,Nat.sub_add_cancel hp]
    exact phase_contact_periodic hd hc hw

theorem phase_contacts_ncard_constant {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p) :
    ∀ i,(phaseContacts d c p i).ncard=(phaseContacts d c p 0).ncard := by
  intro i
  induction i with
  | zero=>rfl
  | succ i ih=>
    exact (phase_contacts_step_bijective hd hc i).ncard_eq.symm.trans ih

end GeneralMultibrot.CenterContactDynamics
