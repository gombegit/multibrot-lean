/-
Private GeneralMultibrot research development.
Distinct precisely marked excluded strip sides cannot overlap.
This is a physical ray-pair and closure argument valid in all degrees.
-/
module
public import GeneralMultibrot.ActualFiniteStripCells
public import GeneralMultibrot.ActualInverseSectorEveryVertex

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualInverseSectorEveryVertex
namespace GeneralMultibrot.ActualExcludedStripSides
set_option maxHeartbeats 1800000

theorem excluded_side_pair_disjoint {d : ℕ} (hd : 2≤d) {c x y : ℂ}
    (hc : c∈multibrotSet d) (hxy : x≠y) {A B P Q : ℝ}
    (hAB : A<B) (hB1 : B<A+1) (hPQ : P<Q) (hQ1 : Q<P+1)
    (hA : A∈landingAngles d hd c x) (hB : B∈landingAngles d hd c x)
    (hP : P∈landingAngles d hd c y) (hQ : Q∈landingAngles d hd c y)
    (hxY : x∈closure (connectedComponentIn (actualClosedRay hd c P y∪actualClosedRay hd c Q y)ᶜ
        (physicalStrip hd c (1,(P+Q)/2))))
    (hyX : y∈closure (connectedComponentIn (actualClosedRay hd c A x∪actualClosedRay hd c B x)ᶜ
        (physicalStrip hd c (1,(A+B)/2)))) :
    Disjoint
      (connectedComponentIn (actualClosedRay hd c A x∪actualClosedRay hd c B x)ᶜ
        (physicalStrip hd c (1,(B+A+1)/2)))
      (connectedComponentIn (actualClosedRay hd c P y∪actualClosedRay hd c Q y)ᶜ
        (physicalStrip hd c (1,(Q+P+1)/2))) := by
  let Gx := actualClosedRay hd c A x∪actualClosedRay hd c B x
  let Gy := actualClosedRay hd c P y∪actualClosedRay hd c Q y
  let Vx := connectedComponentIn Gxᶜ (physicalStrip hd c (1,(A+B)/2))
  let Vy := connectedComponentIn Gyᶜ (physicalStrip hd c (1,(P+Q)/2))
  let Ex := connectedComponentIn Gxᶜ (physicalStrip hd c (1,(B+A+1)/2))
  let Ey := connectedComponentIn Gyᶜ (physicalStrip hd c (1,(Q+P+1)/2))
  have hAL : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x) := by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x) := by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hPL : Tendsto (fun t=>physicalStrip hd c (t,P)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hP
  have hQL : Tendsto (fun t=>physicalStrip hd c (t,Q)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hQ
  obtain ⟨_,hExo,hVEx,hCoverx,_,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  obtain ⟨_,hEyo,hVEy,hCovery,_,_⟩ := dynamical_ray_pair_two_components hd hc hPQ hQ1 hPL hQL
  have hGdis : Disjoint Gx Gy := by
    have hxS : Gx⊆star d hd c x := union_subset (ray_sub_star hd hA) (ray_sub_star hd hB)
    have hyS : Gy⊆star d hd c y := union_subset (ray_sub_star hd hP) (ray_sub_star hd hQ)
    exact (star_disjoint hd hc hxy).mono hxS hyS
  have hyGy : y∈Gy := Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hxGx : x∈Gx := Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hyNoEx : y∉Ex := fun h=>Set.disjoint_left.1 (hVEx.closure_left hExo) hyX h
  have hxNoEy : x∉Ey := fun h=>Set.disjoint_left.1 (hVEy.closure_left hEyo) hxY h
  have hyNoGx : y∉Gx := fun h=>Set.disjoint_left.1 hGdis h hyGy
  have hxNoGy : x∉Gy := fun h=>Set.disjoint_left.1 hGdis hxGx h
  have hyVx : y∈Vx := by
    have he : y∈Vx∪Ex := by change y∈_ ;rw [show Vx∪Ex=Gxᶜ from hCoverx];exact hyNoGx
    exact he.resolve_right hyNoEx
  have hGyConn : IsPreconnected Gy :=
    (isPreconnected_Ici.image _ (completedRay_continuous hd hc hPL).continuousOn).union y
      ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
      ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
      (isPreconnected_Ici.image _ (completedRay_continuous hd hc hQL).continuousOn)
  have hGyVx : Gy⊆Vx := by
    have he := hGyConn.subset_connectedComponentIn hyGy (show Gy⊆Gxᶜ from fun w hw hwG=>
      Set.disjoint_left.1 hGdis hwG hw)
    change Gy⊆connectedComponentIn Gxᶜ (physicalStrip hd c (1,(A+B)/2))
    rwa [connectedComponentIn_eq hyVx]
  have hExAvoid : Ex⊆Gyᶜ := by
    intro z hz h
    exact Set.disjoint_left.1 hVEx (hGyVx h) hz
  have hxEx : x∈closure Ex := by
    have hA' : A+1∈landingAngles d hd c x := by simpa using landingAngles_add_int hA 1
    have h := pair_landing_in_sector_closure hd hc hB1 (show A+1<B+1 by linarith) hB hA'
    have he : actualClosedRay hd c (A+1) x=actualClosedRay hd c A x := by
      rw [closedRay_phase_eq,closedRay_phase_eq,show phaseAngle (A+1)=phaseAngle A by simpa using phaseAngle_add_int A 1]
    rw [he,union_comm] at h
    have ht : (B+(A+1))/2=(B+A+1)/2 := by ring
    rwa [ht] at h
  refine Set.disjoint_left.2 ?_
  intro z hzE hzE'
  have hSub : Ex⊆Ey := by
    have h := isPreconnected_connectedComponentIn.subset_connectedComponentIn hzE hExAvoid
    change Ex⊆connectedComponentIn Gyᶜ (physicalStrip hd c (1,(Q+P+1)/2))
    rwa [connectedComponentIn_eq hzE']
  have hxcl := closure_mono hSub hxEx
  have hGyClosed := (actual_closed_pair_line hd hc hPL hQL).1
  exact hxNoGy ((CutTopology.closure_comp hGyClosed _ hxcl).resolve_left hxNoEy)

end GeneralMultibrot.ActualExcludedStripSides
