/-
Private general-degree Multibrot.
The real inward witness selecting an actual normalized inverse
complementary sheet is furnished by the true critical child, whose
whole material maps to the selected local critical-value child.
-/
module
public import GeneralMultibrot.ActualHybridAttachmentInjection

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualHybridAttachmentInjection
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
noncomputable section
namespace GeneralMultibrot.ActualChildInwardWitness
set_option maxHeartbeats 1600000

/-- The entire actual punctured critical child is on the inward side
of its regular marked boundary pair. Any one of its genuine
nontrivial material points supplies the correct normalized witness,
because the child return image lies in the characteristic-value
child (or its own marked vertex). -/
theorem actual_inward_child_witness {d n:ℕ} (hd:2≤d) {c a b z:ℂ}
    (ha:a∈multibrotSet d) {A B P Q α β:ℝ}
    (hPQ:P<Q) (hQ1:Q<P+1)
    {J:ℂ→ℂ} (hP:P∈landingAngles d hd a (J b)) (hQ:Q∈landingAngles d hd a (J b))
    {C K:Set ℂ} (hCK:C⊆K) (hNon:(C\{z}).Nonempty)
    (hIn:C\{z}⊆inside hd c z α β)
    (hImage:MapsTo ((criticalIter d c)^[n]) C (insert b (K∩inside hd c b A B)))
    (hChart:J '' (K∩inside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) P Q) :
    ∃ w∈K∩inside hd c z α β,
      J ((criticalIter d c)^[n] w)∉inside hd a (J b) Q (P+1) := by
  obtain ⟨w,hw⟩:=hNon
  refine ⟨w,⟨hCK hw.1,hIn hw⟩,?_⟩
  rw [inside_swap]
  have hPL:Tendsto (fun t=>physicalStrip hd a (t,P)) (𝓝[>] 0) (𝓝 (J b)):=by simp only [physicalStrip_eq_angle_ray];exact hP
  have hQL:Tendsto (fun t=>physicalStrip hd a (t,Q)) (𝓝[>] 0) (𝓝 (J b)):=by simp only [physicalStrip_eq_angle_ray];exact hQ
  obtain ⟨_,_,hDis,_,_,_⟩:=dynamical_ray_pair_two_components hd ha hPQ hQ1 hPL hQL
  rcases mem_insert_iff.1 (hImage hw.1) with h|h
  · rw [h]
    have hbCut:J b∈cut hd a (J b) P Q:=Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
    exact fun hz=>connectedComponentIn_subset _ _ hz hbCut
  · have e:J ((criticalIter d c)^[n] w)∈J '' (K∩inside hd c b A B):=mem_image_of_mem J h
    rw [hChart] at e
    exact fun hz=>disjoint_left.1 hDis e.2 hz

/-- Every genuine normalized noncritical successor-sector return is
injective on the corresponding actual parent little material. -/
theorem actual_noncritical_sector_injection {d n:ℕ} (hd:2≤d) {c a b:ℂ}
    {K V T:Set ℂ} {A B P Q:ℝ} {J:ℂ→ℂ}
    (hKV:K⊆V) (hJi:InjOn J V)
    (hConj:∀w∈K,J ((criticalIter d c)^[n] w)=criticalIter d a (J w))
    (hChart:J '' (K∩inside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) P Q)
    (hBij:BijOn (criticalIter d a) (inside hd a (J b) P Q) T) :
    InjOn ((criticalIter d c)^[n]) (K∩inside hd c b A B) := by
  intro x hx y hy he
  have hx' : J x∈J '' (K∩inside hd c b A B):=mem_image_of_mem _ hx
  have hy' : J y∈J '' (K∩inside hd c b A B):=mem_image_of_mem _ hy
  rw [hChart] at hx' hy'
  exact hJi (hKV hx.1) (hKV hy.1) (hBij.injOn hx'.2 hy'.2
    ((hConj x hx.1).symm.trans ((congrArg J he).trans (hConj y hy.1))))

/-- Every genuine old marked attachment target in the complementary
model sector has exactly one preimage in the corresponding true
physical excluded side. This supplies SURJECTIVITY of the old-label
assignment to inverse sheets in addition to return injectivity. -/
theorem actual_excluded_side_unique_marked_fiber {d n:ℕ} (hd:2≤d)
    {c a w₀:ℂ} {K V E S T:Set ℂ} {J:ℂ→ℂ}
    (hKV:K⊆V) (hJi:InjOn J V)
    (hInv:MapsTo ((criticalIter d c)^[n]) K K)
    (hConj:∀w∈K,J ((criticalIter d c)^[n] w)=criticalIter d a (J w))
    (hImg:J '' K=filledJuliaSet d a)
    (hEq:J '' (K∩E)=filledJuliaSet d a∩S)
    (hBij:BijOn (criticalIter d a) S T)
    (hw₀:w₀∈K) (hT:J w₀∈T) :
    ∃! y:ℂ,y∈K∩E∧(criticalIter d c)^[n] y=w₀ := by
  obtain ⟨u,hu,he⟩:=hBij.surjOn hT
  have hM:J w₀∈filledJuliaSet d a:=by rw [←hImg];exact mem_image_of_mem J hw₀
  have huM:u∈filledJuliaSet d a:=by
    rw [←preimage_filledJuliaSet hd a]
    change criticalIter d a u∈filledJuliaSet d a
    rw [he];exact hM
  obtain ⟨y,hy,hey⟩:u∈J '' (K∩E):=hEq.symm ▸ ⟨huM,hu⟩
  have hFy:(criticalIter d c)^[n] y=w₀:=hJi (hKV (hInv hy.1)) (hKV hw₀) (by rw [hConj y hy.1,hey,he])
  refine ⟨y,⟨hy,hFy⟩,?_⟩
  intro z hz
  have hzM:J z∈J '' (K∩E):=mem_image_of_mem J hz.1
  have hyM:J y∈J '' (K∩E):=mem_image_of_mem J hy
  rw [hEq] at hzM hyM
  apply hJi (hKV hz.1.1) (hKV hy.1)
  apply hBij.injOn hzM.2 hyM.2
  exact (hConj z hz.1.1).symm.trans ((congrArg J (hz.2.trans hFy.symm)).trans (hConj y hy.1))

end GeneralMultibrot.ActualChildInwardWitness
