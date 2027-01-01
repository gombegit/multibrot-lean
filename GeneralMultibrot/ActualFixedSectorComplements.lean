/-
True complementary characteristic inverse sector at a dividing fixed
point. Its opposite is exactly the unique large consecutive gap, contains
the actual critical point, and has actual characteristic image endpoints.
No symbolic sector transport or assumed cyclic labeling.
-/
module
public import GeneralMultibrot.ActualInverseSectorEveryVertex
public import GeneralMultibrot.ActualCFreeGapPullback
public import GeneralMultibrot.ActualCharacteristicPath
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualInverseSectorEveryVertex GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCharacteristicPath
open GeneralMultibrot.ActualTubeSheetSelection
noncomputable section
namespace GeneralMultibrot.ActualFixedSectorComplements
set_option maxHeartbeats 600000

theorem opposite_sector_eq {d:ℕ} (hd:2≤d) (c b:ℂ) (A B:ℝ):
    gapSector hd c b B (A+1) =
    connectedComponentIn (actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ
      (physicalStrip hd c (1,(B+A+1)/2)) := by
  have hTurn:phaseAngle (A+1)=phaseAngle A := by simpa only [Int.cast_one] using phaseAngle_add_int A (1:ℤ)
  have hRay:actualClosedRay hd c (A+1) b=actualClosedRay hd c A b := by rw [closedRay_phase_eq,closedRay_phase_eq,hTurn]
  simp only [gapSector,hRay]
  rw [union_comm (actualClosedRay hd c B b) (actualClosedRay hd c A b),show (B+(A+1))/2=(B+A+1)/2 by ring]

/-- The complementary sector is precisely the complement of the closure
of the other sector. In particular the boundary rays are all retained
and not incorrectly included in a disjoint open-side calculation. -/
theorem opposite_sector_compl_closure {d:ℕ} (hd:2≤d) {c b:ℂ} (hc:c∈multibrotSet d)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b) :
    gapSector hd c b B (A+1)=(closure (gapSector hd c b A B))ᶜ := by
  let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
  let U:=gapSector hd c b A B
  let W:=gapSector hd c b B (A+1)
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b) := by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b) := by simp only [physicalStrip_eq_angle_ray];exact hB
  have hTwo:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  dsimp only at hTwo
  rw [←opposite_sector_eq hd c b A B] at hTwo
  obtain ⟨hUo,hWo,hDis,hCover,hLeft,hRight⟩:=hTwo
  have hGcl:G⊆closure U := by
    intro z hz
    rw [show G=actualClosedRay hd c A b∪actualClosedRay hd c B b from rfl] at hz
    rcases hz with hz|hz
    · rw [completed_closedRay_eq] at hz
      rcases hz with hz|⟨t,ht,rfl⟩
      · have hbcl:=pair_landing_in_sector_closure hd hc hAB hB1 hA hB
        have he:=mem_singleton_iff.mp hz
        rw [he]
        exact hbcl
      · have ht0:0<t := ht
        have hR:=actual_raw_sector_boundary_closure hd hc hAB hB1 (H:=t+1) (by linarith) hAL hBL
        rw [←physicalStrip_as_ray]
        exact closure_mono inter_subset_left (hR.2.1 t ⟨ht,by linarith⟩)
    · rw [completed_closedRay_eq] at hz
      rcases hz with hz|⟨t,ht,rfl⟩
      · have hbcl:=pair_landing_in_sector_closure hd hc hAB hB1 hA hB
        have he:=mem_singleton_iff.mp hz
        rw [he]
        exact hbcl
      · have ht0:0<t := ht
        have hR:=actual_raw_sector_boundary_closure hd hc hAB hB1 (H:=t+1) (by linarith) hAL hBL
        rw [←physicalStrip_as_ray]
        exact closure_mono inter_subset_left (hR.2.2 t ⟨ht,by linarith⟩)
  have hCl:closure U⊆Wᶜ := closure_minimal (fun z hzU hzW=>Set.disjoint_left.1 hDis hzU hzW) hWo.isClosed_compl
  apply subset_antisymm
  · intro z hzW hzCl
    exact hCl hzCl hzW
  · intro z hz
    have hzG:z∉G := fun he=>hz (hGcl he)
    have hzUW:z∈U∪W := hCover.symm ▸ hzG
    exact hzUW.resolve_left (fun he=>hz (subset_closure he))

theorem gapSector_int_shift {d:ℕ} (hd:2≤d) (c b:ℂ) (A B:ℝ) (k:ℤ) :
    gapSector hd c b (A+k) (B+k)=gapSector hd c b A B := by
  have hA:actualClosedRay hd c (A+k) b=actualClosedRay hd c A b := by rw [closedRay_phase_eq,closedRay_phase_eq,phaseAngle_add_int]
  have hB:actualClosedRay hd c (B+k) b=actualClosedRay hd c B b := by rw [closedRay_phase_eq,closedRay_phase_eq,phaseAngle_add_int]
  simp only [gapSector,hA,hB,show (A+(k:ℝ)+(B+k))/2=(A+B)/2+k by ring,physical_turn]

end GeneralMultibrot.ActualFixedSectorComplements
