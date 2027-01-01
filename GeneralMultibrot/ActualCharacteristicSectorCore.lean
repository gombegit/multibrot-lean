/-
Shortest-gap sector: exact phase period transfer and true exclusion of
all orbit rays, including every intermediate orbit of the return.
-/
module
public import GeneralMultibrot.ActualShortestSectorInverse
public import GeneralMultibrot.ActualSectorSimplyConnected
public import GeneralMultibrot.UnbrokenPeriodicProfile

@[expose] public section
open Set Function Filter Topology Complex
open scoped Real
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualShortestSectorInverse
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualSectorSimplyConnected
open GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.UnbrokenPeriodicProfile

namespace GeneralMultibrot.ActualCharacteristicSectorCore
set_option maxHeartbeats 1500000

/-- Every angle on every phase of a noncritical exact periodic orbit has
the same **minimal** phase period as a periodic anchor. -/
theorem actual_orbit_angle_exact_period {d p n : ℕ} (hd : 2≤d) {c x : ℂ}
    (hc : c∈multibrotSet d) (hp : ExactPeriodicPoint d c x p)
    (hμ : cycleMultiplier d c x p≠0) (hn : 0<n) {θ : ℝ}
    (hθ : θ∈landingAngles d hd c x)
    (hθper : (phaseAngle θ)^(d^n)=phaseAngle θ)
    (hθmin : ∀ k,0<k→(phaseAngle θ)^(d^k)=phaseAngle θ→n≤k)
    (j : ℕ) {α : ℝ} (hα : α∈landingAngles d hd c (orbitPoint d c x j)) :
      (phaseAngle α)^(d^n)=phaseAngle α ∧
      (∀ k,0<k→(phaseAngle α)^(d^k)=phaseAngle α→n≤k) := by
  let g : ℂ→ℂ := fun z=>z^d
  have hθP : IsPeriodicPt g n (phaseAngle θ) := by
    change (fun z : ℂ=>z^d)^[n] (phaseAngle θ)=phaseAngle θ
    rw [iterate_phase_power,hθper]
  have hθN : minimalPeriod g (phaseAngle θ)=n := by
    have hPos := hθP.minimalPeriod_pos hn
    apply le_antisymm (Nat.le_of_dvd hn hθP.minimalPeriod_dvd)
    apply hθmin _ hPos
    simpa only [g,iterate_phase_power] using (Function.iterate_minimalPeriod (f:=g) (x:=phaseAngle θ))
  let β := (d:ℝ)^j*θ
  have hβL : β∈landingAngles d hd c (orbitPoint d c x j) := phase_lands_iterate hd hc hθ j
  have hβeq : phaseAngle β=g^[j] (phaseAngle θ) := by
    rw [show β=((d^j:ℕ):ℝ)*θ by dsimp [β];push_cast;rfl,phaseAngle_pow]
    simp only [g,iterate_phase_power]
  have hβN : minimalPeriod g (phaseAngle β)=n := by
    rw [hβeq,minimalPeriod_apply_iterate (mk_mem_periodicPts hn hθP),hθN]
  have hβP : (phaseAngle β)^(d^n)=phaseAngle β := by
    have he := Function.iterate_minimalPeriod (f:=g) (x:=phaseAngle β)
    rw [hβN] at he
    simpa only [g,iterate_phase_power] using he
  have hj := exact_periodic_shift hp j
  have hμj : cycleMultiplier d c (orbitPoint d c x j) p≠0 := by
    rwa [cycleMultiplier_periodic_shift hp.periodic]
  have hαP := periodic_anchor_forces_every_landing_phase hd hc hj hμj hn
    (norm_phaseAngle β) (norm_phaseAngle α) hβL hα hβP
  refine ⟨hαP,?_⟩
  intro k hk he
  have hβk := periodic_phase_transfer hd hc hj hμj
    (norm_phaseAngle α) (norm_phaseAngle β) hα hβL hn he hβP
  have hβK : IsPeriodicPt g k (phaseAngle β) := by
    change (fun z : ℂ=>z^d)^[k] (phaseAngle β)=phaseAngle β
    rw [iterate_phase_power,hβk]
  exact Nat.le_of_dvd hk (hβN ▸ hβK.minimalPeriod_dvd)

/-- An incident actual ray whose phase is outside the short arc cannot
enter the physical left sector, even at its landing point. -/
theorem ray_outside_sector_of_angle_exclusion {d : ℕ} (hd : 2≤d)
    {c y z : ℂ} (hc : c∈multibrotSet d) {A B α : ℝ} (hAB : A<B)
    (hB1 : B<A+1) (hA : A∈landingAngles d hd c y)
    (hB : B∈landingAngles d hd c y) (hα : α∈landingAngles d hd c z)
    (havoid : ∀ j : ℤ,α+j∉Ioo A B) :
    Disjoint (actualClosedRay hd c α z)
      (connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
        (physicalStrip hd c (1,(A+B)/2))) := by
  let G := actualClosedRay hd c A y∪actualClosedRay hd c B y
  let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let W := connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  have hAL : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hαL : Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>] 0) (𝓝 z) := by
    simp only [physicalStrip_eq_angle_ray];exact hα
  obtain ⟨hUo,_,hDis,_,_,hHW⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  obtain ⟨k,hk0,hk1⟩ := normalize_angle_interval A α
  have hOutside (t : ℝ) (ht : 0<t) : physicalStrip hd c (t,α)∉U := by
    rw [← physical_turn hd c t α k]
    by_cases hEqA : α+(k:ℝ)=A
    · rw [hEqA]
      intro hU
      exact connectedComponentIn_subset _ _ hU (Or.inl ⟨t,ht.le,by simp [completedRay,extendLanding,ht]⟩)
    · have hA' : A<α+(k:ℝ) := lt_of_le_of_ne hk0 (Ne.symm hEqA)
      have hB' : B≤α+(k:ℝ) := le_of_not_gt (fun h=>havoid k ⟨hA',h⟩)
      rcases hB'.eq_or_lt with hEqB|hgtB
      · rw [← hEqB]
        intro hU
        exact connectedComponentIn_subset _ _ hU (Or.inr ⟨t,ht.le,by simp [completedRay,extendLanding,ht]⟩)
      · intro hU
        exact (Set.disjoint_left.1 hDis) hU
          (hHW ⟨(t,α+k),⟨ht,⟨hgtB,hk1⟩⟩,rfl⟩)
  have hz : z∉U := by
    intro hz
    obtain ⟨t,ht,htU⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and
      (hαL.eventually (hUo.mem_nhds hz))).exists
    exact hOutside t ht htU
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨t,ht,rfl⟩
  change completedRay hd c α z t∉U
  rcases ht.eq_or_lt with h|h
  · subst t;simpa only [completedRay,extendLanding,lt_irrefl,ite_false] using hz
  · simpa only [completedRay,extendLanding,ite_eq_left h] using hOutside t h

/-- The actual critical-value sector selected by shortest angular gap,
conditional only on the local approach statement for this exact
physical sector. This auxiliary interface is subsequently discharged
by a genuine truncated Jordan domain. -/
theorem shortest_gap_critical_value_and_exclusion {d p : ℕ} (hd : 2≤d)
    {c x : ℂ} (hc : c∈multibrotSet d) (hp : ExactPeriodicPoint d c x p)
    (hμ : cycleMultiplier d c x p≠0) {i : ℕ} (_hi : i<p)
    {A B : ℝ} (hAB : A<B) (hB1 : B<A+1)
    (hA : A∈landingAngles d hd c (orbitPoint d c x i))
    (hB : B∈landingAngles d hd c (orbitPoint d c x i))
    (hMin : ∀ j : ℕ,∀ α β,α∈landingAngles d hd c (orbitPoint d c x j) →
        β∈landingAngles d hd c (orbitPoint d c x j) → α<β → β<α+1 → B-A≤β-α)
    (hEx : ∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c x j),α∉Ioo A B)
    (hApproach : TauCeti.IsPreconnectedApproachAt
      (connectedComponentIn
        (actualClosedRay hd c A (orbitPoint d c x i)∪actualClosedRay hd c B (orbitPoint d c x i))ᶜ
        (physicalStrip hd c (1,(A+B)/2))) (orbitPoint d c x i)) :
    let y := orbitPoint d c x i
    let U := connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
      (physicalStrip hd c (1,(A+B)/2))
    c∈U ∧ ∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c y j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) U := by
  dsimp only
  let y := orbitPoint d c x i
  let G := actualClosedRay hd c A y∪actualClosedRay hd c B y
  let a := physicalStrip hd c (1,(A+B)/2)
  let U := connectedComponentIn Gᶜ a
  have hAL : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨hUo,_,_,_,hEU,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hStrip (t : ℝ) (ht : 0<t) (θ : ℝ) (hθ : θ∈Ioo A B) :
      physicalStrip hd c (t,θ)∈U := hEU ⟨(t,θ),⟨ht,hθ⟩,rfl⟩
  have hmid : (A+B)/2∈Ioo A B := ⟨by linarith,by linarith⟩
  have hSC := actual_ray_pair_sector_simplyConnected hd hc hAL hBL
    (show a∉G from connectedComponentIn_subset _ _ (hStrip 1 one_pos _ hmid))
  let j := p-1+i
  let z := orbitPoint d c x j
  have hPred : criticalIter d c z=y := by
    change criticalIter d c (orbitPoint d c x j)=orbitPoint d c x i
    unfold criticalIter
    rw [← orbitPoint_succ]
    have he : j+1=i+p := by dsimp [j];omega
    rw [he,orbitPoint_add,hp.periodic.2]
  have hz0 : z≠0 := by
    intro hz
    apply hμ
    apply (cycleMultiplier_eq_zero_iff hd c x p).2
    exact ⟨j%p,Nat.mod_lt _ hp.1,by rw [← orbitPoint_mod_period hp.periodic j];exact hz⟩
  refine ⟨shortest_gap_forces_critical_value hd hc hz0 hPred hAB hB1 hA hB
    hUo hSC hApproach hStrip (hMin j),?_⟩
  intro k α hα
  have he : orbitPoint d c y k=orbitPoint d c x (k+i) := (orbitPoint_add d c x k i).symm
  apply ray_outside_sector_of_angle_exclusion hd hc hAB hB1 hA hB hα
  intro l
  exact hEx (k+i) _ (he ▸ landingAngles_add_int hα l)

end GeneralMultibrot.ActualCharacteristicSectorCore
