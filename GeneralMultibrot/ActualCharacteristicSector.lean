/-
Actual characteristic critical-value sector for every degree d≥2.
Derived from finite full landing portraits, order, exact return period,
Jordan sector approach, and a genuine global inverse-sheet contradiction.
-/
module
public import GeneralMultibrot.ActualCharacteristicSectorCore
public import GeneralMultibrot.ActualSectorJordanApproach
public import GeneralMultibrot.LevinUniqueCycle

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

namespace GeneralMultibrot.ActualCharacteristicSector
set_option maxHeartbeats 1500000

/-- Actual raw characteristic sector in the repelling portrait case.
All ray angles of the orbit, not only the chosen marks, are excluded
from its interior and all their entire closed physical rays avoid it.
The characteristic pair has the exact fundamental *ray* period n
(which may exceed the dynamical orbit period p). -/
theorem actual_repelling_characteristic_sector {d p n : ℕ} (hd : 2≤d)
    {c x : ℂ} (hc : c∈multibrotSet d) (hp : ExactPeriodicPoint d c x p)
    (hμ : 1<‖cycleMultiplier d c x p‖) (hn : 0<n)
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
      orbitPoint d c y n=y ∧ 1<‖cycleMultiplier d c y n‖ ∧ c∈U ∧
      (∀ j : ℕ,∀ α β,α∈landingAngles d hd c (orbitPoint d c y j)→
        β∈landingAngles d hd c (orbitPoint d c y j)→α<β→β<α+1→B-A≤β-α) ∧
      (∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c y j),
        α∉Ioo A B ∧ Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) U) ∧
      (∀ j : ℕ,orbitPoint d c y j∉U) := by
  have hμ0 : cycleMultiplier d c x p≠0 := norm_ne_zero_iff.1 ((zero_lt_one.trans hμ).ne')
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
  have hy := exact_periodic_shift hp i
  obtain ⟨k,hk⟩ := (show IsPeriodicPt (criticalIter d c) n y from hfix).minimalPeriod_dvd
  rw [hy.2] at hk
  have hk0 : k≠0 := by intro he;rw [he,mul_zero] at hk;omega
  have hμy : 1<‖cycleMultiplier d c y n‖ := by
    rw [hk,cycleMultiplier_multiple hy.periodic,norm_pow,cycleMultiplier_periodic_shift hp.periodic]
    exact one_lt_pow₀ hμ hk0
  refine ⟨i,hi,A,B,hA0,hA1,hAB,hB1,hA,hB,hAP,hBP,hAM,hfix,hμy,hcU,?_,?_,?_⟩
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

end GeneralMultibrot.ActualCharacteristicSector
