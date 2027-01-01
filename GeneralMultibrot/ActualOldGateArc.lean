/-
Private GeneralMultibrot research development.
Exact frontier of the actual truncated sector (stronger export of the
existing genuine Jordan-domain proof), and its single connected gate.
-/
module
public import GeneralMultibrot.ActualOldCriticalGate
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Inside

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.PrimitiveExteriorSeparation
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalBoettcher
open TauCeti
open Classical
namespace GeneralMultibrot.ActualOldGateArc
set_option maxHeartbeats 1800000

theorem actual_truncated_sector_frontier_eq {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B H : ℝ} {q : ℂ} (hH : 0<H) (hAB : A<B) (hB1 : B<A+1)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    frontier (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)) ∩ {z : ℂ | greenPotential d c z<H}) =
      capJordan hd c A B H q := by
  let G := actualClosedRay hd c A q ∪ actualClosedRay hd c B q
  let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let W := connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  let S := U∩{z : ℂ | greenPotential d c z<H}
  let J := capJordan hd c A B H q
  have hJ := capJordan_curve hd hc hH hAB hB1 hlandA hlandB
  have hJformula := capJordan_eq_three_arcs hd c (q:=q) hH hAB
  have hLine := actual_closed_pair_line hd hc hlandA hlandB
  have hgc : Continuous (fun z : ℂ=>greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  obtain ⟨hUo,hWo,hDis,_,hEU,hHW⟩ :=
    dynamical_ray_pair_two_components hd hc hAB hB1 hlandA hlandB
  have hSo : IsOpen S := hUo.inter (isOpen_lt hgc continuous_const)
  have hSp : IsPreconnected S := actual_truncated_left_sector_preconnected hd hc hAB hB1 hH hlandA hlandB
  have hSb : Bornology.IsBounded S :=
    (GeneralMultibrot.ExteriorCovering.isCompact_greenSet hd c (I:=Icc 0 H) isCompact_Icc).isBounded.subset
      (fun z hz=>⟨greenPotential_nonneg d hd c z,hz.2.le⟩)
  have hAg := completedRay_green hd hc hlandA
  have hBg := completedRay_green hd hc hlandB
  have hSJ : S⊆Jᶜ := by
    intro z hz hzJ
    change z∈capJordan hd c A B H q at hzJ
    rw [hJformula] at hzJ
    rcases hzJ with (hA|⟨⟨v,θ⟩,⟨hv,hθ⟩,rfl⟩)|hB
    · exact connectedComponentIn_subset _ _ hz.1 (Or.inl (image_mono Icc_subset_Ici_self hA))
    · change v=H at hv; subst v
      have h1 := hz.2
      change greenPotential d c (physicalStrip hd c (H,θ))<H at h1
      rw [physicalStrip_green hd hc hH] at h1
      exact (lt_irrefl H) h1
    · exact connectedComponentIn_subset _ _ hz.1 (Or.inr (image_mono Icc_subset_Ici_self hB))
  have hFJ : frontier S⊆J := by
    intro z hz
    have hzUcl : z∈closure U := closure_mono inter_subset_left hz.1
    have hSsub : S⊆{z : ℂ | greenPotential d c z≤H} := by
      intro z hz
      exact show greenPotential d c z≤H from hz.2.le
    have hzH : greenPotential d c z≤H := closure_minimal hSsub
      (isClosed_le hgc continuous_const) hz.1
    by_cases hzU : z∈U
    · have he : greenPotential d c z=H := eq_of_le_of_not_lt hzH (fun h => hz.2 (hSo.interior_eq.symm ▸ ⟨hzU,h⟩))
      have hgpos : 0<greenPotential d c z := he.symm ▸ hH
      have hzG : z∉G := connectedComponentIn_subset _ _ hzU
      rcases exterior_point_on_one_side hd hc hAB hB1 hlandA hlandB hgpos hzG with hE|hE
      · obtain ⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩ := hE
        rw [physicalStrip_green hd hc ht] at he
        change t=H at he
        subst t
        change physicalStrip hd c (H,θ)∈capJordan hd c A B H q
        rw [hJformula]
        exact Or.inl (Or.inr ⟨(H,θ),⟨rfl,⟨hθ.1.le,hθ.2.le⟩⟩,rfl⟩)
      · exact (Set.disjoint_left.mp hDis hzU (hHW hE)).elim
    · have hzG := (CutTopology.closure_comp hLine.1 _ hzUcl).resolve_left hzU
      change z∈capJordan hd c A B H q
      rw [hJformula]
      rcases hzG with h|h
      · obtain ⟨u,hu,rfl⟩ := h
        rw [hAg u hu] at hzH
        exact Or.inl (Or.inl ⟨u,⟨hu,hzH⟩,rfl⟩)
      · obtain ⟨u,hu,rfl⟩ := h
        rw [hBg u hu] at hzH
        exact Or.inr ⟨u,⟨hu,hzH⟩,rfl⟩
  let p := physicalStrip hd c (H/2,(A+B)/2)
  have hpS : p∈S := by
    refine ⟨hEU ⟨(H/2,(A+B)/2),⟨half_pos hH,⟨by linarith,by linarith⟩⟩,rfl⟩,?_⟩
    change greenPotential d c (physicalStrip hd c (H/2,(A+B)/2))<H
    rw [physicalStrip_green hd hc (half_pos hH)]
    exact half_lt_self hH
  have hSc : S=connectedComponentIn Jᶜ p :=
    subset_antisymm (hSp.subset_connectedComponentIn hpS hSJ)
      (TauCeti.connectedComponentIn_subset_of_frontier_subset hpS hFJ)
  have hpJ : p∈Jᶜ := hSJ hpS
  have hSfill : S⊆TauCeti.filledHull J \ J := by
    intro z hz
    refine ⟨?_,hSJ hz⟩
    rw [TauCeti.mem_filledHull_iff]
    have hzcomp : z∈connectedComponentIn Jᶜ p := by rw [← hSc]; exact hz
    have hEq := connectedComponentIn_eq hzcomp
    rwa [← hEq,← hSc]
  have hJdom := hJ.isJordanDomain_filledHull_sdiff
  have hfillS : TauCeti.filledHull J \ J ⊆ S := by
    rw [hSc]
    exact hJdom.isConnected.isPreconnected.subset_connectedComponentIn (hSfill hpS) (sdiff_subset_compl _ _)
  have he : S=TauCeti.filledHull J \ J := subset_antisymm hSfill hfillS
  change frontier S=J
  rw [he]
  exact hJ.frontier_filledHull_sdiff

/-- The single actual positive-height boundary gate of the true
truncated sector is the complete closed angular interval [A,B]. -/
theorem actual_truncated_sector_gate_eq {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B H : ℝ} {q : ℂ} (hH : 0<H) (hAB : A<B) (hB1 : B<A+1)
    (hAL : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hBL : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    frontier (connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)) ∩ {z | greenPotential d c z<H}) ∩
        {z | greenPotential d c z=H} = (fun θ=>physicalStrip hd c (H,θ)) '' Icc A B := by
  rw [actual_truncated_sector_frontier_eq hd hc hH hAB hB1 hAL hBL,
    capJordan_eq_three_arcs hd c (q:=q) hH hAB]
  ext z;constructor
  · rintro ⟨(⟨t,ht,rfl⟩|⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩)|⟨t,ht,rfl⟩,hg⟩
    · change greenPotential d c (completedRay hd c A q t)=H at hg
      rw [completedRay_green hd hc hAL t ht.1] at hg
      subst t
      exact ⟨A,⟨le_rfl,hAB.le⟩,by simp [completedRay,extendLanding,hH]⟩
    · change t=H at ht
      subst t
      exact ⟨θ,hθ,rfl⟩
    · change greenPotential d c (completedRay hd c B q t)=H at hg
      rw [completedRay_green hd hc hBL t ht.1] at hg
      subst t
      exact ⟨B,⟨hAB.le,le_rfl⟩,by simp [completedRay,extendLanding,hH]⟩
  · rintro ⟨θ,hθ,rfl⟩
    exact ⟨Or.inl (Or.inr ⟨(H,θ),⟨rfl,hθ⟩,rfl⟩),physicalStrip_green hd hc hH⟩

/-- Its only adjacent old vertex is the common landing, since both
bounding rays are in the exterior other than their common endpoint.
This gives exact old-vertex incidence, not merely an upper bound. -/
theorem actual_critical_cell_only_old_vertex {d : ℕ} (hd : 2≤d) {c y : ℂ}
    (hc : c∈multibrotSet d) {A B H : ℝ} (hAB : A<B) (hB1 : B<A+1) (hH : 0<H)
    (hA : A∈landingAngles d hd c y) (hB : B∈landingAngles d hd c y)
    (hgap : ∀ α∈landingAngles d hd c y,α∉Ioo A B)
    {X : Set ℂ} (hy : y∈X)
    (hOld : ∀ x∈X,(phases d hd c x).Nonempty)
    (hOut : ∀ x∈X,x∉connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
      (physicalStrip hd c (1,(A+B)/2)))
    (hcS : c∈connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ
      (physicalStrip hd c (1,(A+B)/2))) :
    frontier (cell d hd c X H c)∩X={y} ∧
      frontier (cell d hd c X H c)∩{z|greenPotential d c z=H}=
        (fun θ=>physicalStrip hd c (H,θ)) '' Icc A B := by
  have hAL : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y) := by
    simp only [physicalStrip_eq_angle_ray];exact hB
  rw [actual_critical_cell_eq hd hc hAB hB1 hH hA hB hgap hy hOld hOut hcS]
  refine ⟨?_,actual_truncated_sector_gate_eq hd hc hH hAB hB1 hAL hBL⟩
  rw [actual_truncated_sector_frontier_eq hd hc hH hAB hB1 hAL hBL,
    capJordan_eq_three_arcs hd c (q:=y) hH hAB]
  have hXG (x : ℂ) (hx : x∈X) : greenPotential d c x=0 := by
    obtain ⟨u,hu⟩ := hOld x hx
    exact greenPotential_zero_of_mem_filled hd ((isClosed_filledJuliaSet hd c).frontier_subset
      (DynamicalRays.landing_mem_boundary hd (globalChart d hd) hc hu.1 hu.2))
  ext z;constructor
  · rintro ⟨(⟨t,ht,rfl⟩|⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩)|⟨t,ht,rfl⟩,hz⟩
    · have hg := hXG _ hz
      rw [completedRay_green hd hc hAL t ht.1] at hg
      subst t;exact by simp [completedRay,extendLanding]
    · change t=H at ht
      subst t
      have hg := hXG _ hz
      rw [physicalStrip_green hd hc hH] at hg
      exact (hH.ne' hg).elim
    · have hg := hXG _ hz
      rw [completedRay_green hd hc hBL t ht.1] at hg
      subst t;exact by simp [completedRay,extendLanding]
  · rintro rfl
    exact ⟨Or.inl (Or.inl ⟨0,⟨le_rfl,hH.le⟩,by simp [completedRay,extendLanding]⟩),hy⟩

end GeneralMultibrot.ActualOldGateArc
