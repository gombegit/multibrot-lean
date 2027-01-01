/-
Marked sample and cut avoidance derived from an actual characteristic
repelling portrait. This supplies the combinatorial inputs of the
backward chain without assigning symbolic sectors or assuming a
polynomial-like return.
-/
module
public import GeneralMultibrot.ActualCharacteristicSector
public import GeneralMultibrot.ActualSectorSample
public import GeneralMultibrot.ActualBackwardSectorChain
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualCharacteristicSector
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualSectorSample
open GeneralMultibrot.ActualBackwardSectorChain
open GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualCharacteristicSamples
set_option maxHeartbeats 1000000

/-- A completed genuine ray has its exact completed image ray under the
actual polynomial iterate. -/
theorem actual_completed_ray_image_subset {d : ℕ} (hd : 2≤d) {c y : ℂ}
    (hc : c∈multibrotSet d) (a : ℝ) (m : ℕ) :
    (criticalIter d c)^[m] '' actualClosedRay hd c a y ⊆
      actualClosedRay hd c ((d:ℝ)^m*a) (orbitPoint d c y m) := by
  let D : ℝ := (d:ℝ)^m
  have hD : 0<D := by dsimp [D]; positivity
  rintro z ⟨_,⟨t,ht,rfl⟩,rfl⟩
  rcases ht.eq_or_lt with ht|ht
  · subst t
    exact ⟨0,le_rfl,by simp [completedRay,extendLanding,orbitPoint]⟩
  · refine ⟨D*t,(mul_pos hD ht).le,?_⟩
    rw [completedRay,extendLanding,ite_eq_left (mul_pos hD ht),completedRay,extendLanding,ite_eq_left ht]
    exact (physicalStrip_iterate hd hc (q:=(t,a)) ht m).symm

/-- Every genuine backward exponent maps the marked pair into the actual
excluded orbit-ray portrait, hence never into the raw core. -/
theorem actual_characteristic_cut_avoid {d : ℕ} (hd : 2≤d) {c y : ℂ}
    (hc : c∈multibrotSet d) {A B H : ℝ}
    (hA : A∈landingAngles d hd c y) (hB : B∈landingAngles d hd c y)
    (hAvoid : ∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c y j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c y j))
        (connectedComponentIn (actualClosedRay hd c A y ∪ actualClosedRay hd c B y)ᶜ
          (physicalStrip hd c (1,(A+B)/2)))) :
    ∀ m,∀ w∈actualClosedRay hd c A y ∪ actualClosedRay hd c B y,
      (criticalIter d c)^[m] w∉sectorBelow hd c A B H y := by
  intro m w hw hwR
  have hU : (criticalIter d c)^[m] w∈connectedComponentIn
      (actualClosedRay hd c A y ∪ actualClosedRay hd c B y)ᶜ
      (physicalStrip hd c (1,(A+B)/2)) := hwR.1
  rcases hw with hw|hw
  · exact Set.disjoint_left.mp
      (hAvoid m _ (phase_lands_iterate hd hc hA m))
      (actual_completed_ray_image_subset hd hc A m ⟨w,hw,rfl⟩) hU
  · exact Set.disjoint_left.mp
      (hAvoid m _ (phase_lands_iterate hd hc hB m))
      (actual_completed_ray_image_subset hd hc B m ⟨w,hw,rfl⟩) hU

/-- True source sample in the final left sector, and all earlier
right sectors. The exact ray period excludes returning to the same
left angular endpoint before time n. -/
theorem actual_characteristic_backward_samples {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c y : ℂ} (hc : c∈multibrotSet d) {A B H : ℝ}
    (hAB : A<B) (hB1 : B<A+1) (hH : 0<H)
    (hA : A∈landingAngles d hd c y) (hB : B∈landingAngles d hd c y)
    (hAP : (phaseAngle A)^(d^n)=phaseAngle A)
    (hAM : ∀ k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k)
    (hFix : orbitPoint d c y n=y)
    (hEx : ∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c y j),α∉Ioo A B)
    {V : Set ℂ} (hVo : IsOpen V) (hyV : y∈V) :
    let Q := actualClosedRay hd c A y ∪ actualClosedRay hd c B y
    let R := sectorBelow hd c A B H y
    (∃ z∈backwardSource d c n 0 V y ∩ (((criticalIter d c)^[n]) ⁻¹' R),
      z∈connectedComponentIn Qᶜ (physicalStrip hd c (1,(A+B)/2))) ∧
    (∀ k,0<k→k<n→
      ∃ z∈backwardSource d c n k V y ∩ (((criticalIter d c)^[n-k]) ⁻¹' R),
      z∈connectedComponentIn Qᶜ (physicalStrip hd c (1,(B+A+1)/2))) := by
  dsimp only
  have hAL : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray]; exact hA
  have hBL : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray]; exact hB
  have hAP' : phaseAngle ((d:ℝ)^n*A)=phaseAngle A := by
    rw [show (d:ℝ)^n=((d^n:ℕ):ℝ) by push_cast; rfl,phaseAngle_pow,hAP]
  obtain ⟨j,hj⟩ := phaseAngle_eq_iff.mp hAP'
  obtain ⟨hUo,hWo,_,_,hEU,hHW⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  constructor
  · have hFy : (criticalIter d c)^[n] y∈V := by
      change orbitPoint d c y n∈V
      rwa [hFix]
    obtain ⟨z,hz,hzU⟩ := actual_backward_sector_sample hd hc hAB hH (le_rfl : A≤A) hAB
      hAL hAL hBL hB1 j hj hVo hFy
    refine ⟨z,?_,hEU hzU⟩
    simpa only [backwardSource,Nat.sub_zero,iterate_zero,id_eq] using hz
  · intro k hk hkn
    let p := orbitPoint d c y k
    let α := (d:ℝ)^k*A
    obtain ⟨l,hlA,hlA1⟩ := normalize_angle_interval A α
    let b := α+l
    have hαL := phase_lands_iterate hd hc hA k
    have hαL' : Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>] 0) (𝓝 p) := by
      simp only [physicalStrip_eq_angle_ray]; exact hαL
    have hbL : Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p) := by
      simpa only [b,physical_turn] using hαL'
    have hb : b∈landingAngles d hd c p := by
      change Tendsto (rayPt (fun p=>ActualDynamicalBoettcher.globalChi d hd p.1 p.2) c (phaseAngle b)) (𝓝[>] 0) (𝓝 p)
      simpa only [physicalStrip_eq_angle_ray] using hbL
    have hne : b≠A := by
      intro he
      have hph : phaseAngle α=phaseAngle A := (phaseAngle_eq_iff).2 ⟨-l,by push_cast; dsimp [b] at he; linarith⟩
      have hpow : (phaseAngle A)^(d^k)=phaseAngle A := by
        rw [← phaseAngle_pow,show ((d^k:ℕ):ℝ)=(d:ℝ)^k by push_cast; rfl]
        exact hph
      exact (not_le_of_gt hkn) (hAM k hk hpow)
    have hABb : A<b := lt_of_le_of_ne hlA (Ne.symm hne)
    have hBb : B≤b := le_of_not_gt (fun h => hEx k b hb ⟨hABb,h⟩)
    have hDb : phaseAngle ((d:ℝ)^(n-k)*b)=phaseAngle A := by
      have hEq : phaseAngle b=phaseAngle α := (phaseAngle_eq_iff).2 ⟨l,rfl⟩
      rw [show (d:ℝ)^(n-k)=((d^(n-k):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,hEq]
      rw [show α=((d^k:ℕ):ℝ)*A by dsimp [α];push_cast;rfl,phaseAngle_pow,← pow_mul,← pow_add]
      rwa [Nat.add_sub_of_le hkn.le]
    obtain ⟨e,he⟩ := phaseAngle_eq_iff.mp hDb
    have hpV : (criticalIter d c)^[n-k] p∈V := by
      change (criticalIter d c)^[n-k] ((criticalIter d c)^[k] y)∈V
      rw [← iterate_add_apply,Nat.sub_add_cancel hkn.le]
      change orbitPoint d c y n∈V
      rwa [hFix]
    obtain ⟨z,hz,hzW⟩ := actual_backward_sector_sample hd hc hAB hH hBb hlA1
      hbL hAL hBL hB1 e he hVo hpV
    exact ⟨z,hz,hHW hzW⟩

end GeneralMultibrot.ActualCharacteristicSamples
