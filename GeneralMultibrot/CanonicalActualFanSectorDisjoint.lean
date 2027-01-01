/-
Private general-degree Multibrot. Genuine distinct attached-fan
ray-pair sectors are disjoint, not a symbolic angular assertion.
Each physical pair line lies off every other pair line. Its tip
is in the periodic continuum, outside the closure of the other
fan sector by the actual no-cut/exclusion theorem; connectedness
then forces the whole pair line into the opposite sector. Two
fan sectors cannot overlap because this would put one component
inside the other and contradict the real tip closure.
-/
module
public import GeneralMultibrot.CanonicalActualFanBlockMarks
public import GeneralMultibrot.ActualFanSectorExclusion
public import GeneralMultibrot.ActualOrbitPortraitUnlink
public import GeneralMultibrot.ActualRegularAttachmentSides

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualFanSectorExclusion GeneralMultibrot.ActualRegularAttachmentSides
set_option maxHeartbeats 2100000

/-- Two distinct physical marked cusp pairs cut disjoint genuine
fan sectors when each tip is in its own selected closure and
outside the other's closure. -/
theorem actual_two_fan_sectors_disjoint {d : ℕ} (hd : 2≤d) {c p q : ℂ}
    (hc : c∈multibrotSet d) (hpq : p≠q)
    {A B C D : ℝ} (hAB : A<B) (hB1 : B<A+1) (hCD : C<D) (hD1 : D<C+1)
    (hA : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 p))
    (hB : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 p))
    (hC : Tendsto (fun t=>physicalStrip hd c (t,C)) (𝓝[>] 0) (𝓝 q))
    (hD : Tendsto (fun t=>physicalStrip hd c (t,D)) (𝓝[>] 0) (𝓝 q)) :
    let G := actualClosedRay hd c A p∪actualClosedRay hd c B p
    let H := actualClosedRay hd c C q∪actualClosedRay hd c D q
    let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
    let V := connectedComponentIn Hᶜ (physicalStrip hd c (1,(C+D)/2))
    p∈closure U→q∉closure U→p∉closure V→Disjoint U V := by
  dsimp only
  let G := actualClosedRay hd c A p∪actualClosedRay hd c B p
  let H := actualClosedRay hd c C q∪actualClosedRay hd c D q
  let x := physicalStrip hd c (1,(A+B)/2)
  let y := physicalStrip hd c (1,(C+D)/2)
  let x' := physicalStrip hd c (1,(B+A+1)/2)
  let U := connectedComponentIn Gᶜ x
  let W := connectedComponentIn Gᶜ x'
  let V := connectedComponentIn Hᶜ y
  intro hpU hqU hpV
  have hLA : A∈ActualRayReturnOrder.landingAngles d hd c p := by
    change Tendsto (DynamicalRays.rayPt (fun r=>ActualDynamicalBoettcher.globalChi d hd r.1 r.2) c
      (ActualDynamicalRayOrder.phaseAngle A)) (𝓝[>] 0) (𝓝 p)
    simpa only [physicalStrip_eq_angle_ray] using hA
  have hLB : B∈ActualRayReturnOrder.landingAngles d hd c p := by
    change Tendsto (DynamicalRays.rayPt (fun r=>ActualDynamicalBoettcher.globalChi d hd r.1 r.2) c
      (ActualDynamicalRayOrder.phaseAngle B)) (𝓝[>] 0) (𝓝 p)
    simpa only [physicalStrip_eq_angle_ray] using hB
  have hLC : C∈ActualRayReturnOrder.landingAngles d hd c q := by
    change Tendsto (DynamicalRays.rayPt (fun r=>ActualDynamicalBoettcher.globalChi d hd r.1 r.2) c
      (ActualDynamicalRayOrder.phaseAngle C)) (𝓝[>] 0) (𝓝 q)
    simpa only [physicalStrip_eq_angle_ray] using hC
  have hLD : D∈ActualRayReturnOrder.landingAngles d hd c q := by
    change Tendsto (DynamicalRays.rayPt (fun r=>ActualDynamicalBoettcher.globalChi d hd r.1 r.2) c
      (ActualDynamicalRayOrder.phaseAngle D)) (𝓝[>] 0) (𝓝 q)
    simpa only [physicalStrip_eq_angle_ray] using hD
  have hGq : Disjoint G H := by
    dsimp [G,H]
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨completedRay_disjoint_of_distinct_land hd hc hpq hLA hLC,
        completedRay_disjoint_of_distinct_land hd hc hpq hLA hLD⟩,
      disjoint_union_right.mpr ⟨completedRay_disjoint_of_distinct_land hd hc hpq hLB hLC,
        completedRay_disjoint_of_distinct_land hd hc hpq hLB hLD⟩⟩
  have hqC : q∈actualClosedRay hd c C q := ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hqD : q∈actualClosedRay hd c D q := ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hqH : q∈H := Or.inl hqC
  have hHc : IsPreconnected H := (completedRay_preconnected hd hc hLC).union q hqC hqD
    (completedRay_preconnected hd hc hLD)
  have hHsub : H⊆Gᶜ := fun z hz hgz=>disjoint_left.mp hGq hgz hz
  obtain ⟨hU,hW,hUW,hCov,_,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hA hB
  have hqW : q∈W := (hCov.symm ▸ hHsub hqH).resolve_left fun h=>hqU (subset_closure h)
  have hHW : H⊆W := by
    have h := hHc.subset_connectedComponentIn hqH hHsub
    change H⊆connectedComponentIn Gᶜ x'
    rw [connectedComponentIn_eq hqW]
    exact h
  have hUH : U⊆Hᶜ := fun z hz hh=>disjoint_left.mp hUW hz (hHW hh)
  rw [disjoint_left]
  intro z hzU hzV
  have huV : U⊆V := by
    change U⊆connectedComponentIn Hᶜ y
    rw [connectedComponentIn_eq (show z∈V from hzV)]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzU hUH
  exact hpV (closure_mono huV hpU)

/-- Genuine attached fan sector family is pairwise disjoint. Both
closure inputs follow from actual physical compact connected fans,
their distinct single attachments, and actual noncut periodic
petal sector exclusion. -/
theorem actual_attached_fan_sectors_disjoint {d q : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {K : Set ℂ} {F : Fin q→Set ℂ} {p : Fin q→ℂ}
    (hKF : K⊆filledJuliaSet d c) (hpNoncut : ∀ i,IsPreconnected (K\{p i}))
    (hF : ∀ i,F i⊆filledJuliaSet d c) (hFc : ∀ i,IsPreconnected (F i))
    (hNon : ∀ i,(F i\{p i}).Nonempty)
    (hAttach : ∀ i,K∩F i={p i}) (hDis : Pairwise fun i j=>Disjoint (F i) (F j))
    (a b : Fin q→ℝ) (hAB : ∀ i,a i<b i) (hB1 : ∀ i,b i<a i+1)
    (hA : ∀ i,Tendsto (fun t=>physicalStrip hd c (t,a i)) (𝓝[>] 0) (𝓝 (p i)))
    (hB : ∀ i,Tendsto (fun t=>physicalStrip hd c (t,b i)) (𝓝[>] 0) (𝓝 (p i)))
    (hOther : ∀ i,∃ z∈K\{p i},z∈connectedComponentIn
      (actualClosedRay hd c (a i) (p i)∪actualClosedRay hd c (b i) (p i))ᶜ
      (physicalStrip hd c (1,(b i+a i+1)/2)))
    (hFan : ∀ i,F i\{p i}⊆connectedComponentIn
      (actualClosedRay hd c (a i) (p i)∪actualClosedRay hd c (b i) (p i))ᶜ
      (physicalStrip hd c (1,(a i+b i)/2))) :
    Pairwise fun i j=>Disjoint (connectedComponentIn
      (actualClosedRay hd c (a i) (p i)∪actualClosedRay hd c (b i) (p i))ᶜ
      (physicalStrip hd c (1,(a i+b i)/2)))
      (connectedComponentIn
      (actualClosedRay hd c (a j) (p j)∪actualClosedRay hd c (b j) (p j))ᶜ
      (physicalStrip hd c (1,(a j+b j)/2))) := by
  let U := fun i : Fin q=>connectedComponentIn
      (actualClosedRay hd c (a i) (p i)∪actualClosedRay hd c (b i) (p i))ᶜ
      (physicalStrip hd c (1,(a i+b i)/2))
  have hP (i : Fin q) : p i∈K∩F i := by rw [hAttach];exact mem_singleton _
  have hPI : Injective p := by
    intro i j he
    by_contra h
    exact disjoint_left.mp (hDis h) (hP i).2 (he.symm ▸ (hP j).2)
  have hpCl (i : Fin q) : p i∈closure (U i) :=
    closure_mono (hFan i) (closure_puncture_of_connected_nontrivial (hFc i) (hP i).2 (hNon i))
  have hTip (i j : Fin q) (hij : i≠j) : p j∉closure (U i) := by
    obtain ⟨z,hz,hzW⟩ := hOther i
    have hE := (actual_fan_side_excludes_other_fans hd hc (hAB i) (hB1 i) (hA i) (hB i)
      rfl hKF (hpNoncut i) hF hFc hAttach hDis hz hzW).1
    intro he
    have hpEq : p j=p i := mem_singleton_iff.mp (hE ⟨he,(hP j).1⟩)
    exact hij (hPI hpEq).symm
  intro i j hij
  exact actual_two_fan_sectors_disjoint hd hc (fun he=>hij (hPI he))
    (hAB i) (hB1 i) (hAB j) (hB1 j) (hA i) (hB i) (hA j) (hB j)
    (hpCl i) (hTip i j hij) (hTip j i hij.symm)

end GeneralMultibrot.CanonicalFullContinuum
