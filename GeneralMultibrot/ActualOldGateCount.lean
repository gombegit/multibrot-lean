/-
Private general-degree Multibrot. Actual old gate intervals are
positive exterior rectangles terminating on actual old stars. Their
endpoint arms belong to the physical Jordan boundary. Distinct
endpoint phases give at most two endpoints per adjacent center and
therefore at most as many gates as adjacent centers.
-/
module
public import GeneralMultibrot.ActualJordanBoundaryArms
public import GeneralMultibrot.ActualStarCrosscutJordan
public import GeneralMultibrot.ActualShiftedRayModel

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualJordanBoundaryArms
open GeneralMultibrot.ActualShiftedRayModel GeneralMultibrot.ActualCoLandingPeriod
noncomputable section
namespace GeneralMultibrot.ActualOldGateCount
set_option maxHeartbeats 1700000

/-- True rectangle closure contains every positive-height point on
both closed angular sides, including outer equipotential endpoints. -/
theorem physical_gate_rectangle_closure {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d) {Ω:Set ℂ} {A B H:ℝ}
    (hAB:A<B) (hH:0<H)
    (hGate:physicalStrip hd c '' (Ioo 0 H×ˢIoo A B)⊆Ω) :
    ∀t∈Ioc 0 H,∀θ∈Icc A B,physicalStrip hd c (t,θ)∈closure Ω := by
  intro t ht θ hθ
  have hCl:(t,θ)∈closure (Ioo (0:ℝ) H×ˢIoo A B):=by
    rw [closure_prod_eq,closure_Ioo hH.ne,closure_Ioo hAB.ne]
    exact ⟨⟨ht.1.le,ht.2⟩,hθ⟩
  have hOpen:IsOpen {q:ℝ×ℝ|0<q.1}:=isOpen_lt continuous_const continuous_fst
  have hC:ContinuousWithinAt (physicalStrip hd c) (Ioo 0 H×ˢIoo A B) (t,θ):=
    ((continuousOn_physicalStrip hd hc).continuousAt (hOpen.mem_nhds (show 0<(t,θ).1 from ht.1))).continuousWithinAt
  exact closure_mono hGate (hC.mem_closure_image hCl)

/-- One completed endpoint arm of a true gate is entirely in the old
cell's actual boundary, not merely one outer equipotential point. -/
theorem actual_gate_endpoint_arm_in_frontier {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {Ω:Set ℂ} (hΩ:IsOpen Ω) {A B H θ:ℝ}
    (hAB:A<B) (hH:0<H) (hθ:θ∈Icc A B)
    (hLand:θ∈landingAngles d hd c b)
    (hNo:Disjoint (actualClosedRay hd c θ b) Ω)
    (hGate:physicalStrip hd c '' (Ioo 0 H×ˢIoo A B)⊆Ω) :
    completedRay hd c θ b '' Icc 0 H⊆frontier Ω := by
  have hL:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hLand
  have hb: b∈closure Ω:=isClosed_closure.mem_of_tendsto hL
    ((show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ioo 0 H from Ioo_mem_nhdsGT hH).mono (fun t ht=>physical_gate_rectangle_closure hd hc hAB hH hGate t ⟨ht.1,ht.2.le⟩ θ hθ))
  rintro z ⟨t,ht,rfl⟩
  rw [hΩ.frontier_eq]
  refine ⟨?_, fun h=>disjoint_left.1 hNo ⟨t,ht.1,rfl⟩ h⟩
  rcases ht.1.eq_or_lt with h|ht0
  · subst t;simpa [completedRay,extendLanding] using hb
  · simpa [completedRay,extendLanding,ht0] using physical_gate_rectangle_closure hd hc hAB hH hGate t ⟨ht0,ht.2⟩ θ hθ

/-- An actual completed ray truncated at positive Green height is a
simple path from its true landing vertex to the cap point. -/
theorem actual_truncated_arm_path {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {H θ:ℝ} (hH:0<H)
    (hLand:θ∈landingAngles d hd c b) :
    ∃γ:Path b (physicalStrip hd c (H,θ)),Injective γ∧range γ=completedRay hd c θ b '' Icc 0 H := by
  have hL:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hLand
  let f:ℝ→ℂ:=fun t=>completedRay hd c θ b (H*t)
  have hf:Continuous f:=(completedRay_continuous hd hc hL).comp (by fun_prop)
  let γ:Path b (physicalStrip hd c (H,θ)):=
    ⟨⟨fun t=>f t,hf.comp continuous_subtype_val⟩,by simp [f,completedRay,extendLanding],by simp [f,completedRay,extendLanding,hH]⟩
  have hG:=completedRay_green hd hc hL
  refine ⟨γ,?_,?_⟩
  · intro x y e
    have ee:=congrArg (greenPotential d c) e
    change greenPotential d c (completedRay hd c θ b (H*(x:ℝ)))=greenPotential d c (completedRay hd c θ b (H*(y:ℝ))) at ee
    rw [hG _ (mul_nonneg hH.le x.2.1),hG _ (mul_nonneg hH.le y.2.1)] at ee
    exact Subtype.ext (mul_left_cancel₀ hH.ne' ee)
  · ext z;constructor
    · rintro ⟨t,rfl⟩
      exact ⟨H*(t:ℝ),⟨mul_nonneg hH.le t.2.1,by nlinarith [mul_nonneg hH.le (sub_nonneg.mpr t.2.2)]⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      refine ⟨⟨t/H,⟨div_nonneg ht.1 hH.le,(div_le_one hH).2 ht.2⟩⟩,?_⟩
      change completedRay hd c θ b (H*(t/H))=completedRay hd c θ b t
      congr 1 <;> field_simp [hH.ne']

/-- Distinct true gates in the same Jordan cell cannot occupy both
angular sides of the same genuine old ray endpoint. Otherwise the
cell's closure contains an open physical rectangle at that ray and
its Jordan interior contains the ray itself. -/
theorem actual_no_double_side_gate {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {Ω:Set ℂ} (hΩ:TauCeti.IsJordanDomain Ω)
    {A B C H:ℝ} (hAB:A<B) (hBC:B<C) (hH:0<H)
    (hLand:B∈landingAngles d hd c b)
    (hNo:Disjoint (actualClosedRay hd c B b) Ω)
    (hLeft:physicalStrip hd c '' (Ioo 0 H×ˢIoo A B)⊆Ω)
    (hRight:physicalStrip hd c '' (Ioo 0 H×ˢIoo B C)⊆Ω) : False := by
  let V:=physicalStrip hd c '' (Ioo 0 H×ˢIoo A C)
  have hVo:IsOpen V:=physicalStrip_open_image hd hc (isOpen_Ioo.prod isOpen_Ioo) (fun _ h=>h.1.1)
  have hVsub:V⊆closure Ω:=by
    rintro z ⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩
    rcases lt_trichotomy θ B with h|he|h
    · exact subset_closure (hLeft ⟨(t,θ),⟨ht,hθ.1,h⟩,rfl⟩)
    · rw [he];exact physical_gate_rectangle_closure hd hc hAB hH hLeft t ⟨ht.1,ht.2.le⟩ B ⟨hAB.le,le_rfl⟩
    · exact subset_closure (hRight ⟨(t,θ),⟨ht,h,hθ.2⟩,rfl⟩)
  let z:=physicalStrip hd c (H/2,B)
  have hzV:z∈V:=⟨(H/2,B),⟨⟨half_pos hH,half_lt_self hH⟩,hAB,hBC⟩,rfl⟩
  have hzInt:z∈interior (closure Ω):=mem_interior_iff_mem_nhds.mpr (mem_of_superset (hVo.mem_nhds hzV) hVsub)
  have he:Ω=TauCeti.filledHull (frontier Ω)\frontier Ω:=
    hΩ.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded hΩ.isOpen hΩ.isBounded
  have hzΩ:z∈Ω:=by
    rw [he,hΩ.isJordanCurve_frontier.closure_filledHull_sdiff,hΩ.isJordanCurve_frontier.interior_filledHull] at hzInt
    rwa [he]
  have hzRay:z∈actualClosedRay hd c B b:=⟨H/2,(half_pos hH).le,by simp [z,completedRay,extendLanding,half_pos hH]⟩
  exact disjoint_left.1 hNo hzRay hzΩ

end GeneralMultibrot.ActualOldGateCount
