/-
Private GeneralMultibrot research development.
Actual critical-value cell and its sole physical gate from a true
characteristic gap and exclusion of old centres in that open sector.
-/
module
public import GeneralMultibrot.ActualOldStarCells

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualOldCriticalGate
set_option maxHeartbeats 1800000

theorem closedRay_phase_eq {d : ℕ} (hd : 2≤d) (c y : ℂ) (A : ℝ) :
    actualClosedRay hd c A y=closedRay (chi d hd) c (phaseAngle A) y := by
  rw [completed_closedRay_eq]
  congr 1
  unfold stripExp stripComplex phaseAngle
  congr 1
  apply Complex.ext <;> simp

theorem ray_sub_star {d : ℕ} (hd : 2≤d) {c y : ℂ} {A : ℝ}
    (hA : A∈landingAngles d hd c y) :
    actualClosedRay hd c A y⊆star d hd c y := by
  rw [closedRay_phase_eq]
  exact fun _ hz=>mem_iUnion₂.2 ⟨phaseAngle A,⟨norm_phaseAngle A,hA⟩,hz⟩

/-- The characteristic gap genuinely cuts one whole cell, provided the
older dividing centres lie outside it. No ray of any older star can
enter the open cell, even if that star has many incident phases. -/
theorem actual_critical_cell_eq {d : ℕ} (hd : 2≤d) {c y : ℂ}
    (hc : c∈multibrotSet d) {A B H : ℝ} (hAB : A<B) (hB1 : B<A+1) (hH : 0<H)
    (hA : A∈landingAngles d hd c y) (hB : B∈landingAngles d hd c y)
    (hgap : ∀ α∈landingAngles d hd c y,α∉Ioo A B)
    {X : Set ℂ} (hy : y∈X)
    (hOld : ∀ x∈X,(phases d hd c x).Nonempty) :
    let G := actualClosedRay hd c A y∪actualClosedRay hd c B y
    let S := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
    (∀ x∈X,x∉S) → c∈S →
      cell d hd c X H c = S∩{z | greenPotential d c z<H} := by
  dsimp only
  let G := actualClosedRay hd c A y∪actualClosedRay hd c B y
  let S := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  intro hOut hcS
  have hGS : G⊆star d hd c y := union_subset (ray_sub_star hd hA) (ray_sub_star hd hB)
  have hGX : G⊆oldCuts d hd c X := fun z hz=>mem_iUnion₂.2 ⟨y,hy,hGS hz⟩
  have hSep (x : ℂ) (hx : x∈X) : Disjoint (star d hd c x) S := by
    by_cases hxy : x=y
    · subst x
      refine Set.disjoint_left.2 ?_
      intro z hz hzS
      obtain ⟨u,hu,hzu⟩ := mem_iUnion₂.1 hz
      obtain ⟨α,hα⟩ := exists_real_angle hu.1
      have hαL : α∈landingAngles d hd c y := by
        change Tendsto (rayPt (chi d hd) c (phaseAngle α)) _ _
        rw [hα];exact hu.2
      have hzu' : z∈actualClosedRay hd c α y := by
        rwa [closedRay_phase_eq,hα]
      exact Set.disjoint_left.1 (ray_outside_sector_of_angle_exclusion hd hc hAB hB1 hA hB hαL
        (fun k=>hgap _ (landingAngles_add_int hαL k))) hzu' hzS
    · have hSub : star d hd c x⊆Gᶜ := fun z hz hzg=>
        Set.disjoint_left.1 (star_disjoint hd hc hxy) hz (hGS hzg)
      have hST := (star_preconnected hd hc).subset_connectedComponentIn (star_center_mem (hOld x hx)) hSub
      refine Set.disjoint_left.2 ?_
      intro z hz hzs
      have he := (connectedComponentIn_eq (hST hz)).trans (connectedComponentIn_eq hzs).symm
      have hxS : x∈S := by
        change x∈connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
        rw [←he]
        exact mem_connectedComponentIn (hSub (star_center_mem (hOld x hx)))
      exact hOut x hx hxS
  have hAvoid : S⊆(oldCuts d hd c X)ᶜ := by
    intro z hz h
    obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (hSep x hx) hz' hz
  have hcK : c∈filledJuliaSet d c := by
    have h0 := (mem_multibrotSet_iff_zero_mem_filled d c).1 hc
    rw [←preimage_filledJuliaSet hd c] at h0
    simpa only [mem_preimage,criticalIter_zero (by omega : 0<d)] using h0
  have hcH : greenPotential d c c<H := by rw [greenPotential_zero_of_mem_filled hd hcK];exact hH
  have hAL : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hD := actual_truncated_left_sector_preconnected hd hc hAB hB1 hH hAL hBL
  have hDV : S∩{z | greenPotential d c z<H}⊆(truncatedCuts d hd c X H)ᶜ := by
    rintro z ⟨hz,hzH⟩ (he|he)
    · exact hAvoid hz he
    · exact (not_le_of_gt hzH) (show H≤greenPotential d c z from he)
  apply subset_antisymm
  · intro z hz
    have hSub : cell d hd c X H c⊆Gᶜ := fun w hw hwG=>
      connectedComponentIn_subset _ _ hw (Or.inl (hGX hwG))
    have hSC : connectedComponentIn Gᶜ c=S := (connectedComponentIn_eq hcS).symm
    refine ⟨?_,?_⟩
    · change z∈S
      rw [←hSC]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hDV ⟨hcS,hcH⟩)) hSub hz
    · change greenPotential d c z<H
      exact lt_of_not_ge (fun he=>connectedComponentIn_subset _ _ hz (Or.inr (show z∈outer d c H from he)))
  · exact hD.subset_connectedComponentIn ⟨hcS,hcH⟩ hDV

end GeneralMultibrot.ActualOldCriticalGate
