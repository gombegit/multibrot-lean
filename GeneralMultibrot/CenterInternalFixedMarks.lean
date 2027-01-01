module

public import GeneralMultibrot.CenterPhaseDynamics
public import GeneralMultibrot.CenterContactClassification

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification
open GeneralMultibrot.PowerCovering GeneralMultibrot.FatouComponentCover

namespace GeneralMultibrot.CenterInternalFixedMarks

set_option maxHeartbeats 2000000

/-- Exact power return on every actual closed marked Fatou phase of
a center, including every boundary point. -/
theorem actual_marked_phase_return {d p : ℕ} {c : ℂ} (hp : 0<p)
    (G : MarkedPhaseFamily d p c) :
    ∀ j<p,∀ u∈closedBall (0:ℂ) 1,
      (criticalIter d c)^[p] (G.H j u)=G.H j (u^d) := by
  let F := criticalIter d c
  have htail : ∀ k j : ℕ,1≤j→j+k≤p→∀ u∈closedBall (0:ℂ) 1,
      F^[k] (G.H j u)=G.H (j+k) u := by
    intro k
    induction k with
    | zero=>intro j hj hjp u hu; simp
    | succ k ih=>
      intro j hj hjp u hu
      rw [Function.iterate_succ_apply',ih j hj (by omega) u hu]
      have h := G.step (j+k) (show j+k∈Ico 1 p from ⟨by omega,by omega⟩) u hu
      simpa [Nat.add_assoc] using h
  have hprefix : ∀ j : ℕ,0<j→j≤p→∀ u∈closedBall (0:ℂ) 1,
      F^[j] (G.H 0 u)=G.H j (u^d) := by
    intro j hj hjp u hu
    have hu' : u^d∈closedBall (0:ℂ) 1 := by
      rw [mem_closedBall_zero_iff,norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hu)
    have he : F^[j] (G.H 0 u)=F^[j-1] (F (G.H 0 u)) := by
      rw [←Function.iterate_succ_apply,show (j-1).succ=j by omega]
    have hcrit : F (G.H 0 u)=G.H 1 (u^d) := G.critical u hu
    rw [he,hcrit,htail (j-1) 1 (by omega) (by omega) _ hu']
    congr 2
    omega
  intro j hj u hu
  by_cases hj0 : j=0
  · subst j
    have h := hprefix p hp le_rfl u hu
    rw [G.periodic] at h; exact h
  · have hji : 1≤j := by omega
    have h1 := htail (p-j) j hji (by omega) u hu
    have hidx : j+(p-j)=p := by omega
    rw [hidx,G.periodic] at h1
    calc
      _=F^[j] (F^[p-j] (G.H j u)) := by rw [←Function.iterate_add_apply,hidx]
      _=F^[j] (G.H 0 u) := by rw [h1]
      _=G.H j (u^d) := hprefix j (by omega) hj.le u hu

def phaseBoundaryFixed (d p : ℕ) (c : ℂ) (j : ℕ) : Set ℂ :=
  {z | z∈frontier (phaseFatou d c j) ∧ orbitPoint d c z p=z}

/-- The d−1 interior boundary fixed marks are genuine physical points:
exactly d−1 points of each actual periodic Fatou boundary are fixed
by the full center return. The proof uses the real marked chart
on the closed disk, not merely symbolic angle counting. -/
theorem actual_center_phase_boundary_fixed_count {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) (j : ℕ) (hj : j<p) :
    (phaseBoundaryFixed d p c j).ncard=d-1 := by
  obtain ⟨G⟩ := actual_marked_phase_family hd hc
  obtain ⟨C,hC⟩ := G.chart j hj.le
  let U := phaseFatou d c j
  have hUo : IsOpen U := fatouComponent_isOpen d c _
  have hUinner : BijOn (G.H j) (ball 0 1) U := hC.symm ▸ C.bijInner
  have hUclosed : BijOn (G.H j) (closedBall 0 1) (closure U) := hC.symm ▸ C.bijClosed
  have hboundary : BijOn (G.H j) (sphere 0 1) (frontier U) := by
    refine ⟨?_,hUclosed.injOn.mono sphere_subset_closedBall,?_⟩
    · intro u hu
      have hcl := hUclosed.mapsTo (sphere_subset_closedBall hu)
      refine ⟨hcl,?_⟩
      rw [hUo.interior_eq]
      intro h
      obtain ⟨v,hv,he⟩ := hUinner.surjOn h
      have he' := hUclosed.injOn (ball_subset_closedBall hv) (sphere_subset_closedBall hu) he
      rw [he'] at hv
      exact not_lt_of_ge (mem_sphere_zero_iff_norm.1 hu).ge (mem_ball_zero_iff.1 hv)
    · intro z hz
      obtain ⟨u,hu,he⟩ := hUclosed.surjOn hz.1
      have hu1 := mem_closedBall_zero_iff.1 hu
      refine ⟨u,mem_sphere_zero_iff_norm.2 (le_antisymm hu1 ?_),he⟩
      by_contra! h
      exact hz.2 (hUo.interior_eq.symm ▸ he ▸ hUinner.mapsTo (mem_ball_zero_iff.2 h))
  let R := {u : ℂ | u^(d-1)=1}
  have hd1 : 0<d-1 := by omega
  have hRs : R⊆sphere 0 1 := by
    intro u hu
    exact mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one hu hd1.ne')
  have hFix : Set.BijOn (G.H j) R (phaseBoundaryFixed d p c j) := by
    refine ⟨?_,hUclosed.injOn.mono (hRs.trans sphere_subset_closedBall),?_⟩
    · intro u hu
      refine ⟨hboundary.mapsTo (hRs hu),?_⟩
      change (criticalIter d c)^[p] (G.H j u)=G.H j u
      rw [actual_marked_phase_return hc.periodic.1 G j hj u (sphere_subset_closedBall (hRs hu))]
      have he : u^d=u := by
        rw [show d=(d-1)+1 by omega,pow_succ,show u^(d-1)=1 from hu,one_mul]
      rw [he]
    · intro z hz
      obtain ⟨u,hu,he⟩ := hboundary.surjOn hz.1
      have hreturn := actual_marked_phase_return hc.periodic.1 G j hj u (sphere_subset_closedBall hu)
      rw [he] at hreturn
      have hfix : (criticalIter d c)^[p] z=z := hz.2
      rw [hfix,←he] at hreturn
      have hu' : u^d∈closedBall (0:ℂ) 1 := by
        rw [mem_closedBall_zero_iff,norm_pow,mem_sphere_zero_iff_norm.1 hu,one_pow]
      have hpow : u=u^d := hUclosed.injOn (sphere_subset_closedBall hu) hu' hreturn
      have hnonzero : u≠0 := by intro h; simpa [h] using (mem_sphere_zero_iff_norm.1 hu)
      have hroot : u^(d-1)=1 := by
        have heq : u^(d-1)*u=1*u := by rw [←pow_succ,show d-1+1=d by omega,one_mul,←hpow]
        exact mul_right_cancel₀ hnonzero heq
      exact ⟨u,hroot,he⟩
  rw [←hFix.ncard_eq]
  change Nat.card {u : ℂ // u^(d-1)=1}=d-1
  exact powerFiber_natCard (d-1) hd1 1 one_ne_zero

theorem actual_phase_contacts_subset_boundary_fixed {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) (j : ℕ) : phaseContacts d c p j⊆phaseBoundaryFixed d p c j := by
  intro z hz
  have hzJ := actual_phase_contact_frontier hd hc hz
  have hzU : z∉phaseFatou d c j := fun h=>hzJ.2 (connectedComponentIn_subset _ _ h)
  have hfront : z∈frontier (phaseFatou d c j) := by
    refine ⟨hz.1,?_⟩
    have hopen : IsOpen (phaseFatou d c j) := fatouComponent_isOpen d c _
    rwa [hopen.interior_eq]
  exact ⟨hfront,phase_contact_periodic hd hc hz⟩

/-- When actual interphase contact occurs, precisely one of the d−1
fixed internal boundary marks is shared with another phase. Thus
exactly d−2 of these physical fixed marks are not interphase
contacts; this does not identify the number of parameter rays. -/
theorem actual_center_unshared_fixed_marks_count {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) (hContact : (phaseContacts d c p 0).Nonempty)
    (j : ℕ) (hj : j<p) :
    (phaseBoundaryFixed d p c j\phaseContacts d c p j).ncard=d-2 := by
  obtain ⟨q,g,hg,hgp,hdiv,hrep,hG,hgroups⟩ := actual_center_contact_classification hd hc hContact
  have hcount := actual_center_phase_boundary_fixed_count hd hc j hj
  have hf : (phaseBoundaryFixed d p c j).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hcount]; omega)
  rw [Set.ncard_sdiff' (actual_phase_contacts_subset_boundary_fixed hd hc j) hf,hcount,hG j,Set.ncard_singleton]
  omega


end GeneralMultibrot.CenterInternalFixedMarks
