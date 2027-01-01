/-
Actual characteristic critical-value sector also at a nonzero neutral orbit.
Derived from finite full landing portraits, order, exact return period,
Jordan sector approach, and a genuine global inverse-sheet contradiction.
-/
module
public import GeneralMultibrot.ActualCharacteristicSectorCore
public import GeneralMultibrot.ActualSectorJordanApproach
public import GeneralMultibrot.LevinUniqueCycle
public import GeneralMultibrot.ActualSatelliteAllPhaseCard

@[expose] public section
open Set Function Filter Topology Complex
open scoped Real
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualShortestSectorInverse
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback

namespace GeneralMultibrot.UnboundedNeutralCharacteristic
set_option maxHeartbeats 1500000

/-- Actual raw characteristic sector in the repelling portrait case.
All ray angles of the orbit, not only the chosen marks, are excluded
from its interior and all their entire closed physical rays avoid it.
The characteristic pair has the exact fundamental *ray* period n
(which may exceed the dynamical orbit period p). -/
theorem actual_nonzero_characteristic_sector {d p n : ℕ} (hd : 2≤d)
    {c x : ℂ} (hc : c∈multibrotSet d) (hp : ExactPeriodicPoint d c x p)
    (hμ0 : cycleMultiplier d c x p≠0) (hn : 0<n)
    {θ θ' : ℝ} (hθ : θ∈landingAngles d hd c x)
    (hθ' : θ'∈landingAngles d hd c x) (hneq : phaseAngle θ≠phaseAngle θ')
    (hθper : (phaseAngle θ)^(d^n)=phaseAngle θ)
    (hθmin : ∀ k,0<k→(phaseAngle θ)^(d^k)=phaseAngle θ→n≤k) :
    ∃ i<p,∃ A B : ℝ,0≤A ∧ A<1 ∧ A<B ∧ B<A+1 ∧
      let y := orbitPoint d c x i
      let U := connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
        (physicalStrip hd c (1,(A+B)/2))
      A∈landingAngles d hd c y ∧ B∈landingAngles d hd c y ∧
      (phaseAngle A)^(d^n)=phaseAngle A ∧ (phaseAngle B)^(d^n)=phaseAngle B ∧
      (∀ k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k) ∧
      orbitPoint d c y n=y ∧ c∈U ∧
      (∀ j : ℕ,∀ α β,α∈landingAngles d hd c (orbitPoint d c y j)→
        β∈landingAngles d hd c (orbitPoint d c y j)→α<β→β<α+1→B-A≤β-α) ∧
      (∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c y j),
        α∉Ioo A B ∧ Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) U) ∧
      (∀ j : ℕ,orbitPoint d c y j∉U) := by
  obtain ⟨i,hi,A,B,hA0,hA1,hAB,hB1,hA,hB,hMin,hEx⟩ :=
    exists_shortest_actual_orbit_gap hd hc hp hμ0 hn hθ hθ' hneq hθper
  let y := orbitPoint d c x i
  let U := connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
      (physicalStrip hd c (1,(A+B)/2))
  have hAL : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y) := by
    simp only [ActualOrbitPortraitUnlink.physicalStrip_eq_angle_ray];exact hA
  have hBL : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y) := by
    simp only [ActualOrbitPortraitUnlink.physicalStrip_eq_angle_ray];exact hB
  have hApp : TauCeti.IsPreconnectedApproachAt U y :=
    TauCeti.isPreconnectedApproachAt_of_forall_exists_isPreconnected_superset
      (fun r hr=>actual_sector_local_approach hd hc hAB hB1 hAL hBL hr)
  obtain ⟨hcU,hAvoid⟩ := shortest_gap_critical_value_and_exclusion hd hc hp hμ0 hi hAB hB1 hA hB hMin hEx hApp
  obtain ⟨hAP,hAM⟩ := actual_orbit_angle_exact_period hd hc hp hμ0 hn hθ hθper hθmin i hA
  obtain ⟨hBP,_⟩ := actual_orbit_angle_exact_period hd hc hp hμ0 hn hθ hθper hθmin i hB
  have hfix : orbitPoint d c y n=y := by
    have he := image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) n hA
    rw [hAP] at he
    exact tendsto_nhds_unique he hA
  refine ⟨i,hi,A,B,hA0,hA1,hAB,hB1,hA,hB,hAP,hBP,hAM,hfix,hcU,?_,?_,?_⟩
  · intro j α β ha hb
    rw [← orbitPoint_add] at ha hb
    exact hMin _ α β ha hb
  · intro j α hα
    refine ⟨?_,hAvoid j α hα⟩
    rw [← orbitPoint_add] at hα
    exact hEx _ _ hα
  · intro j hj
    let a := (d:ℝ)^j*A
    have ha : a∈landingAngles d hd c (orbitPoint d c y j) := phase_lands_iterate hd hc hA j
    exact Set.disjoint_left.1 (hAvoid j a ha)
      ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩ hj

open ActualSatellitePortraitCard ActualSatelliteAllPhaseCard ActualCFreeGapPullback

/-- Actual ray cardinal q at every point of a repelling satellite
orbit, from any two genuine co-landing rays and the known exact
absolute ray period p*q. A true characteristic mark is constructed
internally; all its geometry and complete count are already verified. -/
theorem actual_nonzero_satellite_orbit_phase_count {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c x:ℂ} (hc:c∈multibrotSet d) (hp:ExactPeriodicPoint d c x p)
    (hμ0:cycleMultiplier d c x p≠0) {A B:ℝ}
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    (hAB:phaseAngle A≠phaseAngle B)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k → (phaseAngle A)^(d^k)=phaseAngle A → p*q≤k) :
    ∀j:ℕ,Nat.card (actualLandedPhases d hd c (orbitPoint d c x j))=q := by
  have hn:0<p*q := Nat.mul_pos hp.1 (by omega)
  obtain ⟨i,hi,a,b,_,_,haB,hb1,hA',hB',hAper,hBper,hAmin,hfix,hcU,hMin,hEx,hAvoid⟩ :=
    actual_nonzero_characteristic_sector hd hc hp hμ0 hn hA hB hAB hAP hAM
  let y:=orbitPoint d c x i
  have hy:=exact_periodic_shift hp i
  have hμy:cycleMultiplier d c y p≠0 := by dsimp [y];rwa [cycleMultiplier_periodic_shift hp.periodic]
  have hCardY:=actual_satellite_characteristic_phase_count hd hq hc hy hμy hA' hB' haB hb1 hAper hAmin hcU hMin
    (fun j t ht=>(hEx j t ht).1) (fun j t ht=>(hEx j t ht).2)
  have hpn:p≤p*q := by simpa using Nat.mul_le_mul_left p (show 1≤q by omega)
  obtain ⟨e,_⟩:=actual_landed_phases_equiv_for_orbit hd hn hc hp hμ0 hA hAP hAM (hi.le.trans hpn)
  have hCardX:= (Nat.card_congr e).trans hCardY
  intro j
  have hj:j%p<p := Nat.mod_lt _ hp.1
  obtain ⟨e',_⟩:=actual_landed_phases_equiv_for_orbit hd hn hc hp hμ0 hA hAP hAM (hj.le.trans hpn)
  rw [orbitPoint_mod_period hp.periodic j]
  exact (Nat.card_congr e').symm.trans hCardX


end GeneralMultibrot.UnboundedNeutralCharacteristic
