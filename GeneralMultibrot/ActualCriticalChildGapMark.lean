/-
Private general-degree Multibrot.
Every raw-strip boundary pair is genuinely consecutive, using the
exact finite strip intersection and actual exclusion of all incident
rays. At the common divider the critical-child inward sector is
therefore one complete adjacent gap. All other children lie in its
outside, whose old-return injectivity is already supplied by the
true complementary inverse sheet.
-/
module
public import GeneralMultibrot.ActualRawStripNesting
public import GeneralMultibrot.ActualOldAttachmentRefine
public import GeneralMultibrot.ActualRegularAttachmentSides

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualOldAttachmentRefine
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualSatelliteTwoSidedChild
noncomputable section
namespace GeneralMultibrot.ActualCriticalChildGapMark
set_option maxHeartbeats 1900000

/-- If no actual ray incident at a selected raw boundary vertex
enters the true raw strip, its selected complete pair is consecutive.
Near that vertex every other selected inward side is genuinely open,
so any intervening ray would necessarily enter the strip. -/
theorem actual_raw_boundary_pair_consecutive {d l:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H)
    {W:Set ℂ} {x:Fin l→ℂ} {A B:Fin l→ℝ} (hxI:Injective x)
    (hxCl:∀j,x j∈closure W) (hxK:∀j,x j∈filledJuliaSet d c)
    (hAng:∀j,A j<B j∧B j<A j+1∧A j∈landingAngles d hd c (x j)∧B j∈landingAngles d hd c (x j))
    (hEq:W={z|greenPotential d c z<H}∩⋂j,inside hd c (x j) (A j) (B j))
    (hAvoid:∀j,∀θ∈landingAngles d hd c (x j),Disjoint (actualClosedRay hd c θ (x j)) W) :
    ∀j,NextGap (landingAngles d hd c (x j)) (A j) (B j) := by
  intro j
  obtain ⟨hAB,hB1,hA,hB⟩:=hAng j
  refine ⟨hA,hB,hAB,hB1.le,?_⟩
  intro θ hθ hθI
  let I:=fun k=>inside hd c (x k) (A k) (B k)
  have hIO(k:Fin l):IsOpen (I k):=by
    obtain ⟨hLR,hR1,hL,hR⟩:=hAng k
    have hLL:Tendsto (fun t=>physicalStrip hd c (t,A k)) (𝓝[>] 0) (𝓝 (x k)):=by simp only [physicalStrip_eq_angle_ray];exact hL
    have hRL:Tendsto (fun t=>physicalStrip hd c (t,B k)) (𝓝[>] 0) (𝓝 (x k)):=by simp only [physicalStrip_eq_angle_ray];exact hR
    exact (dynamical_ray_pair_two_components hd hc hLR hR1 hLL hRL).1
  have hOther(k:Fin l) (hk:k≠j):x j∈I k:=by
    obtain ⟨hLR,hR1,hL,hR⟩:=hAng k
    have hLL:Tendsto (fun t=>physicalStrip hd c (t,A k)) (𝓝[>] 0) (𝓝 (x k)):=by simp only [physicalStrip_eq_angle_ray];exact hL
    have hRL:Tendsto (fun t=>physicalStrip hd c (t,B k)) (𝓝[>] 0) (𝓝 (x k)):=by simp only [physicalStrip_eq_angle_ray];exact hR
    have hLine:=actual_closed_pair_line hd hc hLL hRL
    have hWsub:W⊆I k:=by rw [hEq];exact fun z hz=>mem_iInter.1 hz.2 k
    have hjCl:=closure_mono hWsub (hxCl j)
    have hjNo:x j∉cut hd c (x k) (A k) (B k):=by
      intro h
      have e:x j∈filledJuliaSet d c∩cut hd c (x k) (A k) (B k):=⟨hxK j,h⟩
      change x j∈filledJuliaSet d c∩(actualClosedRay hd c (A k) (x k)∪actualClosedRay hd c (B k) (x k)) at e
      rw [hLine.2] at e
      exact hk (hxI (show x j=x k from e)).symm
    exact (CutTopology.closure_comp hLine.1 _ hjCl).resolve_right hjNo
  let N:={z:ℂ|greenPotential d c z<H}∩⋂k:Fin l,if k=j then univ else I k
  have hNopen:IsOpen N:=by
    have hGreen:IsOpen {z:ℂ|greenPotential d c z<H}:=isOpen_lt
      ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
    apply hGreen.inter
    apply isOpen_iInter_of_finite
    intro k
    by_cases e:k=j
    · simp [e]
    · simpa [e] using hIO k
  have hxN:x j∈N:=by
    refine ⟨?_,mem_iInter.2 (fun k=>?_ )⟩
    · change greenPotential d c (x j)<H
      rw [greenPotential_zero_of_mem_filled hd (hxK j)];exact hH
    · by_cases e:k=j
      · simp [e]
      · simpa [e] using hOther k e
  have hθL:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>] 0) (𝓝 (x j)):=by simp only [physicalStrip_eq_angle_ray];exact hθ
  obtain ⟨t,ht,htN⟩:=((show ∀ᶠ t:ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and
    (hθL.eventually (hNopen.mem_nhds hxN))).exists
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A j)) (𝓝[>] 0) (𝓝 (x j)):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B j)) (𝓝[>] 0) (𝓝 (x j)):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hLeft:physicalStrip hd c (t,θ)∈I j:=(dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL).2.2.2.2.1
    ⟨(t,θ),⟨ht,hθI⟩,rfl⟩
  have hW:physicalStrip hd c (t,θ)∈W:=by
    rw [hEq]
    refine ⟨htN.1,mem_iInter.2 (fun k=>?_ )⟩
    by_cases he:k=j
    · subst k;exact hLeft
    · have e:=mem_iInter.1 htN.2 k
      simpa [he] using e
  have hRay:physicalStrip hd c (t,θ)∈actualClosedRay hd c θ (x j):=⟨t,ht.le,by simp [completedRay,extendLanding,ht]⟩
  exact disjoint_left.1 (hAvoid j θ hθ) hRay hW

/-- Other complete adjacent gaps than that of the actual critical
child all lie in its true complementary excluded side. Return
injectivity on that one side alone forces at most one surviving old
neighbor in any noncritical child; no additional sector-univalence
assumption is necessary. -/
theorem actual_other_child_at_most_one_old_neighbor {d n:ℕ}
    (hd:2≤d) {c β b:ℂ} (hc:c∈multibrotSet d)
    {ι:Type*} {u y:ι→ℂ} {A B:ι→ℝ}
    (hy:Injective y)
    (hOld:∀i,A i<B i∧B i<A i+1∧A i∈landingAngles d hd c (y i)∧B i∈landingAngles d hd c (y i))
    (hU:∀i,u i=y i∨u i∈outside hd c (y i) (A i) (B i))
    {K:Set ℂ} (hYK:∀i,y i∈K) (hYF:∀i,(criticalIter d c)^[n] (y i)=β)
    {P Q R S:ℝ}
    (hPQ:NextGap (landingAngles d hd c b) P Q) (hQ1:Q<P+1)
    (hRS:NextGap (landingAngles d hd c b) R S) (hS1:S<R+1)
    (hNe:phaseAngle P≠phaseAngle R)
    (hb:∀i,b∈inside hd c (y i) (A i) (B i))
    (hSurvive:∀i,u i∈inside hd c b R S)
    (hInj:InjOn ((criticalIter d c)^[n]) (K∩outside hd c b P Q)) :
    Subsingleton ι := by
  have hOther:=other_adjacent_gap_in_opposite_side hd hc hPQ hQ1 hRS hS1 hNe
  refine ⟨fun i j=>?_⟩
  have hLabel(k:ι):y k∈outside hd c b P Q:=by
    obtain ⟨hAB,hB1,hA,hB⟩:=hOld k
    exact (actual_old_center_new_sector_label hd hc hAB hB1 hPQ.2.2.1 hQ1 hA hB hPQ.1 hPQ.2.1
      (hb k) (hU k)).2.mp (hOther (hSurvive k))
  exact hy (hInj ⟨hYK i,hLabel i⟩ ⟨hYK j,hLabel j⟩ ((hYF i).trans (hYF j).symm))

end GeneralMultibrot.ActualCriticalChildGapMark
