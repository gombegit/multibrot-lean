/-
SPDX-License-Identifier: Apache-2.0
Coherent physical charts through all Fatou preimages of a unicritical
center. Marked chart maps are pulled back from one actual coherent
cycle family at the minimal dynamical entry level. They commute with
all forward noncritical maps and with the true degree-d critical map.
-/
module
public import GeneralMultibrot.CenterPhaseDynamics
public import GeneralMultibrot.CenterAllFatouCharts

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterAllFatouCharts GeneralMultibrot.CenterActualBasin
open GeneralMultibrot.CenterPhaseCoherence GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.PrimitiveRegulatedCore

namespace GeneralMultibrot.CenterComponentDynamics
noncomputable section
set_option maxHeartbeats 5000000

/-- Exact first-entry chart certificate, retaining marked phase, level,
physical image equality, minimality, and full closed-disk return map. -/
structure EntryChart {d p : ℕ} {c : ℂ} (P : MarkedPhaseFamily d p c) (V : Set ℂ) where
  level : ℕ
  phase : Fin p
  center : ℂ
  G : ClosedPhaseChart V center
  image : (criticalIter d c)^[level] '' V=fatouComponent d c ((criticalIter d c)^[phase.val] 0)
  minimal : ∀ k<level,∀ i:Fin p,(criticalIter d c)^[k] '' V≠fatouComponent d c ((criticalIter d c)^[i.val] 0)
  equation : ∀ u∈closedBall (0:ℂ) 1,(criticalIter d c)^[level] (G.H u)=P.H phase.val u

/-- Every actual component admits the specific marked entry certificate
with the prescribed coherent cycle family. -/
theorem actual_entry_chart {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p)
    (P : MarkedPhaseFamily d p c) {V : Set ℂ} (hV : Comp (filledJuliaSet d c) V) : Nonempty (EntryChart P V) := by
  classical
  let F := criticalIter d c
  let B : ∀ j:Fin p,ClosedPhaseChart (fatouComponent d c (F^[j.val] 0)) (F^[j.val] 0) :=
    fun j=>Classical.choose (P.chart j.val j.isLt.le)
  have hB : ∀ j:Fin p,P.H j.val=(B j).H := fun j=>Classical.choose_spec (P.chart j.val j.isLt.le)
  obtain ⟨m,j,w,H,hImg,hMin,hEq⟩ := actual_first_entry_chart hd hc B hV
  exact ⟨⟨m,j,w,H,hImg,hMin,fun u hu=>(hEq u hu).trans (congrFun (hB j) u).symm⟩⟩

/-- True image of an actual Fatou component under the unicritical
polynomial is again a physical Fatou component. -/
theorem fatou_comp_image {d : ℕ} (hd : 2≤d) {c : ℂ} {V : Set ℂ}
    (hV : Comp (filledJuliaSet d c) V) : Comp (filledJuliaSet d c) (criticalIter d c '' V) := by
  obtain ⟨w,hw,rfl⟩ := hV
  have hw' : criticalIter d c w∈interior (filledJuliaSet d c) := by rwa [←preimage_interior_filled hd c] at hw
  exact ⟨_,hw',image_fatouComponent hd hw⟩

/-- Iterates before first physical cycle entry never encounter the
critical component, so the exact entry map is injective within the
actual open preimage component. -/
theorem entry_iterate_injective {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p)
    {P : MarkedPhaseFamily d p c} {V : Set ℂ} (hV : Comp (filledJuliaSet d c) V) (G : EntryChart P V) :
    InjOn ((criticalIter d c)^[G.level]) V := by
  obtain ⟨w,hw,rfl⟩ := hV
  have hA : ∀ i<G.level,0∉fatouComponent d c ((criticalIter d c)^[i] w) := by
    intro i hi h0
    have h := connectedComponentIn_eq h0
    apply G.minimal i hi ⟨0,hc.periodic.1⟩
    change (criticalIter d c)^[i] '' fatouComponent d c w=fatouComponent d c 0
    rw [iterate_image_fatouComponent hd hw];exact h
  exact (noncritical_iterates_bijOn hd hw G.level hA).injOn

/-- The critical component is hit exactly at entry level zero with
phase zero; no strictly preperiodic component contains the critical
point. -/
theorem critical_in_entry_iff {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p)
    {P : MarkedPhaseFamily d p c} {V : Set ℂ} (hV : Comp (filledJuliaSet d c) V) (G : EntryChart P V) :
    0∈V↔G.level=0∧G.phase.val=0 := by
  let F := criticalIter d c
  have hp := hc.periodic.1
  have hPer : F^[p] 0=0 := hc.periodic.2
  have hExact : ∀ j,0<j→j<p→F^[j] 0≠0 := by
    intro j hj hjp he
    have hh := IsPeriodicPt.minimalPeriod_le hj (show IsPeriodicPt F j 0 from he)
    rw [hc.2] at hh;omega
  constructor
  · intro h
    have hV0 : V=fatouComponent d c 0 := hV.eq_comp h
    have hl : G.level=0 := by
      by_contra hne
      apply G.minimal 0 (Nat.pos_of_ne_zero hne) ⟨0,hp⟩
      simpa using hV0
    have hj : G.phase.val=0 := by
      by_contra hne
      have hImg := G.image
      rw [hl,iterate_zero,image_id] at hImg
      exact center_phase_noncritical hd hp hPer hExact (Nat.pos_of_ne_zero hne) G.phase.isLt (hImg ▸ h)
    exact ⟨hl,hj⟩
  · rintro ⟨hl,hj⟩
    have he := G.image
    rw [hl,hj] at he
    simp only [iterate_zero,image_id] at he
    exact he.symm ▸ mem_connectedComponentIn (center_orbit_interior hd hp hPer 0)

/-- Exact entry level decreases by one under forward image outside the
cycle; the entry phase is the same. Proof uses only minimality and the
actual image equality plus distinct physical open cycle phases. -/
theorem positive_entry_step_level {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p)
    {P : MarkedPhaseFamily d p c} {V : Set ℂ} (G : EntryChart P V)
    (H : EntryChart P (criticalIter d c '' V)) (hm : 0<G.level) :
    G.level=H.level+1∧G.phase=H.phase := by
  let F := criticalIter d c
  have hN : ∀ n : ℕ,F^[n] '' (F '' V)=F^[n+1] '' V := by
    intro n;rw [iterate_succ,image_comp]
  have hG : F^[G.level-1] '' (F '' V)=fatouComponent d c (F^[G.phase.val] 0) := by
    rw [hN,show G.level-1+1=G.level by omega];exact G.image
  have hH : F^[H.level+1] '' V=fatouComponent d c (F^[H.phase.val] 0) := by rw [←hN];exact H.image
  have hle : H.level≤G.level-1 := by
    by_contra! hn
    exact H.minimal (G.level-1) hn G.phase hG
  have hle' : G.level≤H.level+1 := by
    by_contra! hn
    exact G.minimal (H.level+1) hn H.phase hH
  have he : G.level=H.level+1 := by omega
  refine ⟨he,?_⟩
  by_contra hne
  have hne' : G.phase.val≠H.phase.val := fun h=>hne (Fin.ext h)
  have hG' := G.image
  rw [he] at hG'
  exact center_actual_phase_distinct hd hc G.phase.isLt H.phase.isLt hne' (hG'.symm.trans hH)

/-- Actual forward image of a positive-entry physical chart commutes
exactly with the chosen chart of its target, on the entire closed disk. -/
theorem positive_entry_forward_chart {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p)
    {P : MarkedPhaseFamily d p c} {V : Set ℂ} (hV : Comp (filledJuliaSet d c) V)
    (G : EntryChart P V) (H : EntryChart P (criticalIter d c '' V)) (hm : 0<G.level) :
    ∀ u∈closedBall (0:ℂ) 1,criticalIter d c (G.G.H u)=H.G.H u := by
  let F := criticalIter d c
  obtain ⟨hl,hj⟩ := positive_entry_step_level hd hc G H hm
  have hi := entry_iterate_injective hd hc (fatou_comp_image hd hV) H
  have heOpen : EqOn (F∘G.G.H) H.G.H (ball 0 1) := by
    intro u hu
    have hz : F (G.G.H u)∈F '' V := mem_image_of_mem _ (G.G.bijInner.mapsTo hu)
    apply hi hz (H.G.bijInner.mapsTo hu)
    change F^[H.level] (F (G.G.H u))=F^[H.level] (H.G.H u)
    rw [←iterate_succ_apply,show H.level.succ=G.level by omega,G.equation u (ball_subset_closedBall hu),H.equation u (ball_subset_closedBall hu),hj]
  have hF : Continuous F := by unfold F criticalIter;fun_prop
  exact eqOn_closedBall_of_eqOn_ball (hF.comp_continuousOn G.G.cont) H.G.cont heOpen

/-- The exact local covering exponent in a coherently marked actual
Fatou component is d iff that component contains the critical point,
and 1 otherwise. The equation holds on the physical closed charts. -/
theorem entry_forward_chart {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p)
    {P : MarkedPhaseFamily d p c} {V : Set ℂ} (hV : Comp (filledJuliaSet d c) V)
    (G : EntryChart P V) (H : EntryChart P (criticalIter d c '' V)) :
    letI := Classical.propDecidable (0∈V)
    ∀ u∈closedBall (0:ℂ) 1,criticalIter d c (G.G.H u)=H.G.H (u^(if 0∈V then d else 1)) := by
  classical
  let F := criticalIter d c
  intro u hu
  by_cases hm : 0<G.level
  · have h0 : 0∉V := fun h=>(Nat.ne_of_gt hm) ((critical_in_entry_iff hd hc hV G).1 h).1
    simp only [h0,ite_false,pow_one]
    exact positive_entry_forward_chart hd hc hV G H hm u hu
  have hm0 : G.level=0 := by omega
  have hp := hc.periodic.1
  have hG : V=fatouComponent d c (F^[G.phase.val] 0) := by simpa [hm0] using G.image
  let k : Fin p := ⟨(G.phase.val+1)%p,Nat.mod_lt _ hp⟩
  have hNext : F^[G.phase.val+1] 0=F^[k.val] 0 := by
    change F^[G.phase.val+1] 0=F^[(G.phase.val+1)%p] 0
    by_cases hlt : G.phase.val+1<p
    · rw [Nat.mod_eq_of_lt hlt]
    · have he : G.phase.val+1=p := by have := G.phase.isLt;omega
      rw [he,Nat.mod_self,show F^[p] 0=0 from hc.periodic.2];simp
  have hIW : F '' V=fatouComponent d c (F^[k.val] 0) := by
    rw [hG,image_fatouComponent hd (show F^[G.phase.val] 0∈interior (filledJuliaSet d c) from
      center_orbit_interior hd hp hc.periodic.2 G.phase.val)]
    change fatouComponent d c (F (F^[G.phase.val] 0))=fatouComponent d c (F^[k.val] 0)
    rw [show F (F^[G.phase.val] 0)=F^[G.phase.val+1] 0 from (iterate_succ_apply' F G.phase.val 0).symm,hNext]
  have hH0 : H.level=0 := by
    by_contra hne
    exact H.minimal 0 (Nat.pos_of_ne_zero hne) k (by simpa using hIW)
  have hHk : H.phase=k := by
    by_contra hne
    have hH := H.image
    rw [hH0,iterate_zero,image_id] at hH
    exact center_actual_phase_distinct hd hc H.phase.isLt k.isLt (fun he=>hne (Fin.ext he)) (hH.symm.trans hIW)
  have hEC : ∀ w∈closedBall (0:ℂ) 1,G.G.H w=P.H G.phase.val w := by
    intro w hw;simpa [hm0] using G.equation w hw
  have hEC' : ∀ w∈closedBall (0:ℂ) 1,H.G.H w=P.H k.val w := by
    intro w hw;simpa [hH0,hHk] using H.equation w hw
  rw [hEC u hu]
  by_cases hG0 : G.phase.val=0
  · have h0 : 0∈V := (critical_in_entry_iff hd hc hV G).2 ⟨hm0,hG0⟩
    simp only [h0,ite_true,hG0]
    have hu' : u^d∈closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hu))
    rw [hEC' _ hu',P.critical u hu]
    by_cases hl : 1<p
    · have hk : k.val=1 := by simp [k,hG0,Nat.mod_eq_of_lt hl]
      rw [hk]
    · have hp1 : p=1 := by omega
      have hk : k.val=0 := by simp [k,hG0,hp1]
      rw [hk,←hp1,P.periodic]
  · have h0 : 0∉V := fun h=>hG0 ((critical_in_entry_iff hd hc hV G).1 h).2
    simp only [h0,ite_false,pow_one]
    rw [hEC' u hu,P.step G.phase.val ⟨Nat.pos_of_ne_zero hG0,G.phase.isLt⟩ u hu]
    by_cases hl : G.phase.val+1<p
    · have hk : k.val=G.phase.val+1 := Nat.mod_eq_of_lt hl
      rw [hk]
    · have he : G.phase.val+1=p := by have := G.phase.isLt;omega
      have hk : k.val=0 := by simp [k,he]
      rw [he,hk,P.periodic]


end
end GeneralMultibrot.CenterComponentDynamics
