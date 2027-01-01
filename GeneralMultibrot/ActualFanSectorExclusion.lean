/-
Private GeneralMultibrot research development.
A genuine pair of ray arms at a fan tip excludes every other attached
fan from the closed fan-side region. No boundary regularity of the
underlying bush or of ordinary conformal charts is needed.
-/
module
public import GeneralMultibrot.ActualPeriodicFanIncidence
public import GeneralMultibrot.ActualDynamicalRaySectors

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualFanSectorExclusion
set_option maxHeartbeats 1500000

/-- A closed physical ray pair at p divides the genuine filled Julia set
only at p. Any connected continuum in that set avoiding p, attached to
a point of the opposite sector, lies in the opposite sector. -/
theorem connected_filled_subset_same_sector {d : ℕ} (hd : 2≤d) {c p : ℂ}
    (hc : c∈multibrotSet d) {A B : ℝ}
    (hA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 p))
    (hB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 p))
    {K : Set ℂ} (hK : IsPreconnected K) (hKF : K⊆filledJuliaSet d c)
    (hp : p∉K) {a z : ℂ} (ha : a∈K)
    (haS : a∈connectedComponentIn (actualClosedRay hd c A p∪actualClosedRay hd c B p)ᶜ z) :
    K⊆connectedComponentIn (actualClosedRay hd c A p∪actualClosedRay hd c B p)ᶜ z := by
  let G := actualClosedRay hd c A p∪actualClosedRay hd c B p
  have hLine := actual_closed_pair_line hd hc hA hB
  have hSub : K⊆Gᶜ := by
    intro w hw hG
    have he : w∈filledJuliaSet d c∩G := ⟨hKF hw,hG⟩
    rw [hLine.2,mem_singleton_iff] at he
    exact hp (he ▸ hw)
  have hKC := hK.subset_connectedComponentIn ha hSub
  change K⊆connectedComponentIn Gᶜ z
  rw [connectedComponentIn_eq haS]
  exact hKC

/-- Exact exclusion of all non-designated fans from a chosen physical
sector closure. K is the periodic bush, F j the genuinely disjoint
rotated inverse fans, pVec their true attachment points to K.
The only selection input is that K\{p} belongs to the opposite sector
(one sample point plus its noncut connectedness). -/
theorem actual_fan_side_excludes_other_fans {d q : ℕ} (hd : 2≤d) {c p : ℂ}
    (hc : c∈multibrotSet d) {A B : ℝ} (hAB : A<B) (hB1 : B<A+1)
    (hA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 p))
    (hB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 p))
    {K : Set ℂ} {F : Fin q→Set ℂ} {pVec : Fin q→ℂ} {i : Fin q}
    (hpi : pVec i=p) (hKF : K⊆filledJuliaSet d c)
    (hKc : IsPreconnected (K\{p}))
    (hF : ∀ j,F j⊆filledJuliaSet d c) (hFc : ∀ j,IsPreconnected (F j))
    (hAttach : ∀ j,K∩F j={pVec j}) (hDis : Pairwise fun j k=>Disjoint (F j) (F k))
    {a : ℂ} (ha : a∈K\{p})
    (haW : a∈connectedComponentIn (actualClosedRay hd c A p∪actualClosedRay hd c B p)ᶜ
      (physicalStrip hd c (1,(B+A+1)/2))) :
    let U := connectedComponentIn (actualClosedRay hd c A p∪actualClosedRay hd c B p)ᶜ
      (physicalStrip hd c (1,(A+B)/2))
    (closure U∩K ⊆ {p}) ∧
      closure U∩(K∪⋃ j,F j)⊆K∪F i := by
  dsimp only
  let G := actualClosedRay hd c A p∪actualClosedRay hd c B p
  let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let W := connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  obtain ⟨_,hWo,hUW,_,_,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hA hB
  have hKsub : K\{p}⊆W :=
    connected_filled_subset_same_sector hd hc hA hB hKc (sdiff_subset.trans hKF)
      (by simp) ha haW
  have hpF : p∈F i := by
    have he : p∈K∩F i := by rw [hAttach i,hpi];simp
    exact he.2
  have hFsub (j : Fin q) (hj : j≠i) : F j⊆W := by
    have hpj : p∉F j := fun he=>Set.disjoint_left.1 (hDis hj) he hpF
    have hA' : pVec j∈K∩F j := by rw [hAttach];simp
    have hpjK : pVec j∈K\{p} := ⟨hA'.1,fun he=>hpj (he ▸ hA'.2)⟩
    exact connected_filled_subset_same_sector hd hc hA hB (hFc j) (hF j)
      hpj hA'.2 (hKsub hpjK)
  have hcl : Disjoint (closure U) W := by
    apply Disjoint.closure_left _ hWo
    exact hUW
  constructor
  · rintro z ⟨hz,hzK⟩
    by_contra! hzp
    exact Set.disjoint_left.1 hcl hz (hKsub ⟨hzK,hzp⟩)
  · rintro z ⟨hz,hzA⟩
    rcases hzA with hzK|hzF
    · exact Or.inl hzK
    · obtain ⟨j,hj⟩ := mem_iUnion.1 hzF
      by_cases he : j=i
      · exact Or.inr (he ▸ hj)
      · exact (Set.disjoint_left.1 hcl hz (hFsub j he hj)).elim

end GeneralMultibrot.ActualFanSectorExclusion
