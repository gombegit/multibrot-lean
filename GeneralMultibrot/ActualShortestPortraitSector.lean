/-
Shortest physical orbit-portrait gap for actual unicritical polynomials.
All incident rays are proved finite from a genuine periodic anchor, and
the absence of other orbit angles is proved from actual unlinking.
-/
module
public import GeneralMultibrot.ActualFiniteLandingPortrait
public import GeneralMultibrot.ActualOrbitPortraitUnlink

@[expose] public section
open Set Function Filter Topology Complex
open scoped Real
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualOrbitPortraitUnlink

namespace GeneralMultibrot.ActualShortestPortraitSector
set_option maxHeartbeats 1500000

theorem phase_lands_iterate {d : ℕ} (hd : 2≤d) {c x : ℂ} (hc : c∈multibrotSet d)
    {θ : ℝ} (hθ : θ∈landingAngles d hd c x) (i : ℕ) :
    (d:ℝ)^i*θ∈landingAngles d hd c (orbitPoint d c x i) := by
  have h := image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle θ) i hθ
  change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle ((d:ℝ)^i*θ)))
    (𝓝[>] 0) (𝓝 (orbitPoint d c x i))
  rw [show (d:ℝ)^i=((d^i:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
  exact h

theorem orbitPoint_mod_period {d p : ℕ} {c x : ℂ} (hp : PeriodicPointOfPeriod d c x p) (i : ℕ) :
    orbitPoint d c x i=orbitPoint d c x (i%p) :=
  ((show IsPeriodicPt (criticalIter d c) p x from hp.2).iterate_mod_apply i).symm

theorem periodic_orbit_nonzero_multiplier {d p : ℕ} (hd : 2≤d) {c x : ℂ}
    (hp : PeriodicPointOfPeriod d c x p) (hμ : cycleMultiplier d c x p≠0) (i : ℕ) :
    cycleMultiplier d c x i≠0 := by
  intro h
  obtain ⟨j,hj,hz⟩ := (cycleMultiplier_eq_zero_iff hd c x i).1 h
  apply hμ
  exact (cycleMultiplier_eq_zero_iff hd c x p).2
    ⟨j%p,Nat.mod_lt _ hp.1,(orbitPoint_mod_period hp j).symm ▸ hz⟩

theorem two_angles_all_phases {d p : ℕ} (hd : 2≤d) {c x : ℂ} (hc : c∈multibrotSet d)
    (hp : PeriodicPointOfPeriod d c x p) (hμ : cycleMultiplier d c x p≠0)
    {A B : ℝ} (hA : A∈landingAngles d hd c x) (hB : B∈landingAngles d hd c x)
    (hAB : phaseAngle A≠phaseAngle B) (i : ℕ)
    {γ : ℝ} (_hγ : γ∈landingAngles d hd c (orbitPoint d c x i)) :
    ∃ δ∈landingAngles d hd c (orbitPoint d c x i),phaseAngle γ≠phaseAngle δ := by
  have ha := phase_lands_iterate hd hc hA i
  have hb := phase_lands_iterate hd hc hB i
  have hne : phaseAngle ((d:ℝ)^i*A)≠phaseAngle ((d:ℝ)^i*B) := by
    intro he
    apply hAB
    rw [show (d:ℝ)^i=((d^i:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,phaseAngle_pow] at he
    exact landing_power_injective hd (globalChart d hd) hc (periodic_orbit_nonzero_multiplier hd hp hμ i)
      (norm_phaseAngle A) (norm_phaseAngle B) hA hB he
  by_cases h : phaseAngle γ=phaseAngle ((d:ℝ)^i*A)
  · exact ⟨_,hb,h ▸ hne⟩
  · exact ⟨_,ha,h⟩

theorem normalize_angle_interval (a x : ℝ) :
    ∃ k : ℤ,a≤x+k ∧ x+k<a+1 := by
  refine ⟨-⌊x-a⌋,?_,?_⟩
  · have h := Int.floor_le (x-a)
    push_cast;linarith
  · have h := Int.lt_floor_add_one (x-a)
    push_cast;linarith

theorem exact_periodic_shift {d p : ℕ} {c x : ℂ} (hp : ExactPeriodicPoint d c x p) (i : ℕ) :
    ExactPeriodicPoint d c (orbitPoint d c x i) p := by
  have hx : x∈periodicPts (criticalIter d c) := mk_mem_periodicPts hp.1 hp.periodic.2
  refine ⟨hp.1,?_⟩
  rw [show orbitPoint d c x i=(criticalIter d c)^[i] x from rfl,minimalPeriod_apply_iterate hx,hp.2]

/-- The actual shortest angular gap among periodic orbit-portrait rays.
Every ray landing at any point of the actual orbit lies outside its
open interval, including all previously unmarked landing angles. -/
theorem exists_shortest_actual_orbit_gap {d p n : ℕ} (hd : 2≤d) {c x : ℂ}
    (hc : c∈multibrotSet d) (hp : ExactPeriodicPoint d c x p)
    (hμ : cycleMultiplier d c x p≠0) (hn : 0<n)
    {θ θ' : ℝ} (hθ : θ∈landingAngles d hd c x) (hθ' : θ'∈landingAngles d hd c x)
    (hne : phaseAngle θ≠phaseAngle θ') (hper : (phaseAngle θ)^(d^n)=phaseAngle θ) :
    ∃ i<p,∃ A B : ℝ,0≤A ∧ A<1 ∧ A<B ∧ B<A+1 ∧
      A∈landingAngles d hd c (orbitPoint d c x i) ∧
      B∈landingAngles d hd c (orbitPoint d c x i) ∧
      (∀ j : ℕ,∀ α β,α∈landingAngles d hd c (orbitPoint d c x j) →
        β∈landingAngles d hd c (orbitPoint d c x j) → α<β → β<α+1 → B-A≤β-α) ∧
      (∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c x j),α∉Ioo A B) := by
  classical
  let Θ : ℕ→Set ℝ := fun i=>landingAngles d hd c (orbitPoint d c x i)
  have hθi (i : ℕ) : (d:ℝ)^i*θ∈Θ i := phase_lands_iterate hd hc hθ i
  have hPeri (i : ℕ) : (phaseAngle ((d:ℝ)^i*θ))^(d^n)=phaseAngle ((d:ℝ)^i*θ) := by
    rw [show (d:ℝ)^i=((d^i:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,← pow_mul,mul_comm,pow_mul,hper]
  have hFin (i : ℕ) : (Θ i∩Ico 0 1).Finite :=
    finite_actual_landing_angles hd hc (exact_periodic_shift hp i)
      (by rwa [cycleMultiplier_periodic_shift hp.periodic]) hn (hθi i) (hPeri i)
  let T := ⋃ i : Fin p, Θ i.val∩Ico (0:ℝ) 1
  have hT : T.Finite := Set.finite_iUnion (fun i=>hFin i)
  let V := T ∪ (fun a : ℝ=>a+1) '' T
  have hV : V.Finite := hT.union (hT.image _)
  let S : Set (ℕ×ℝ×ℝ) := {v | v.1<p ∧ v.2.1∈Ico (0:ℝ) 1 ∧
      v.2.1∈Θ v.1 ∧ v.2.2∈Θ v.1 ∧ v.2.1<v.2.2 ∧ v.2.2<v.2.1+1}
  have hS : S.Finite := by
    refine ((finite_lt_nat p).prod (hT.prod hV)).subset ?_
    intro v hv
    have ha : v.2.1∈T := mem_iUnion.2 ⟨⟨v.1,hv.1⟩,hv.2.2.1,hv.2.1⟩
    have hb0 : 0<v.2.2 := hv.2.1.1.trans_lt hv.2.2.2.2.1
    have hb2 : v.2.2<2 := by linarith [hv.2.1.2,hv.2.2.2.2.2]
    have hb : v.2.2∈V := by
      by_cases h : v.2.2<1
      · exact Or.inl (mem_iUnion.2 ⟨⟨v.1,hv.1⟩,hv.2.2.2.1,⟨hb0.le,h⟩⟩)
      · refine Or.inr ⟨v.2.2-1,mem_iUnion.2 ⟨⟨v.1,hv.1⟩,?_,?_,?_⟩,by simp⟩
        · convert landingAngles_add_int hv.2.2.2.1 (-1) using 1 <;> simp [sub_eq_add_neg]
        · linarith
        · linarith
    exact ⟨hv.1,ha,hb⟩
  have hSnon : S.Nonempty := by
    obtain ⟨k,hk0,hk1⟩ := normalize_angle_interval 0 θ
    let a := θ+(k:ℝ)
    obtain ⟨l,hl0,hl1⟩ := normalize_angle_interval a θ'
    have ha : a∈Θ 0 := by simpa [Θ,a,orbitPoint_zero] using landingAngles_add_int hθ k
    have hb : θ'+l∈Θ 0 := by simpa [Θ,orbitPoint_zero] using landingAngles_add_int hθ' l
    have hlt : a<θ'+l := by
      refine lt_of_le_of_ne hl0 ?_
      intro he
      apply hne
      have hs := congrArg phaseAngle he
      simpa [a,phaseAngle_add_int] using hs
    exact ⟨(0,a,θ'+l),hp.1,⟨hk0,by simpa using hk1⟩,ha,hb,hlt,hl1⟩
  obtain ⟨v,hv,hmin⟩ := Set.exists_min_image S (fun v=>v.2.2-v.2.1) hS hSnon
  let i := v.1
  let A := v.2.1
  let B := v.2.2
  have hAB : A<B := hv.2.2.2.2.1
  have hB1 : B<A+1 := hv.2.2.2.2.2
  have hA : A∈Θ i := hv.2.2.1
  have hB : B∈Θ i := hv.2.2.2.1
  have hMin (j : ℕ) (α β : ℝ) (ha : α∈Θ j) (hb : β∈Θ j) (hab : α<β) (hb1 : β<α+1) :
      B-A≤β-α := by
    let l := j%p
    have hl : l<p := Nat.mod_lt _ hp.1
    have hx : orbitPoint d c x j=orbitPoint d c x l := orbitPoint_mod_period hp.periodic j
    have ha' : α∈Θ l := by simpa [Θ,← hx] using ha
    have hb' : β∈Θ l := by simpa [Θ,← hx] using hb
    obtain ⟨k,hk0,hk1⟩ := normalize_angle_interval 0 α
    have hha := landingAngles_add_int ha' k
    have hhb := landingAngles_add_int hb' k
    have hS' : (l,α+k,β+k)∈S :=
      ⟨hl,⟨hk0,by simpa using hk1⟩,hha,hhb,by linarith,by linarith⟩
    have h := hmin _ hS'
    change B-A≤(β+(k:ℝ))-(α+(k:ℝ)) at h
    linarith
  refine ⟨i,hv.1,A,B,hv.2.1.1,hv.2.1.2,hAB,hB1,hA,hB,hMin,?_⟩
  intro j
  intro α ha hInside
  by_cases he : orbitPoint d c x j=orbitPoint d c x i
  · have ha' : α∈Θ i := by simpa [Θ,← he] using ha
    have h := hMin i A α hA ha' hInside.1 (hInside.2.trans hB1)
    linarith [hInside.2]
  · obtain ⟨β,hβ,hneq⟩ := two_angles_all_phases hd hc hp.periodic hμ hθ hθ' hne j ha
    obtain ⟨k,hk0,hk1⟩ := normalize_angle_interval A β
    let β' := β+(k:ℝ)
    have hb' : β'∈Θ j := landingAngles_add_int hβ k
    have hneq' : phaseAngle α≠phaseAngle β' := by simpa [β',phaseAngle_add_int] using hneq
    have hneA : β'≠A := by
      intro hh
      have hTmp : A∈Θ j := hh ▸ hb'
      exact he (tendsto_nhds_unique hTmp hA)
    have hneB : β'≠B := by
      intro hh
      have hTmp : B∈Θ j := hh ▸ hb'
      exact he (tendsto_nhds_unique hTmp hB)
    have hβA : A<β' := lt_of_le_of_ne hk0 hneA.symm
    have hβB : β'<B := by
      by_contra! h
      have hβOut : β'∈Ioo B (A+1) := ⟨lt_of_le_of_ne h hneB.symm,hk1⟩
      exact actual_unlink_real hd hc (Ne.symm he) hAB hB1 hA hB ha hb' hInside hβOut
    rcases lt_trichotomy α β' with h|rfl|h
    · have hh := hMin j α β' ha hb' h (by linarith [hInside.1,hB1,hβB])
      linarith [hInside.1,hβB]
    · exact hneq' rfl
    · have hh := hMin j β' α hb' ha h (by linarith [hInside.2,hB1,hβA])
      linarith [hInside.2,hβA]

end GeneralMultibrot.ActualShortestPortraitSector
