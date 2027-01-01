/-
Private general-degree Multibrot. AL6.5 finite raw gate obstruction:
an actual old angular gate with two distinct adjacent old centers
cannot miss the marked raw source of the same bush. The proof uses
only the d genuine disjoint closed excluded sides, global filled
connectedness, and the verified no-bypass statement.
-/
module
public import GeneralMultibrot.ActualExcludedClosedPieces
public import GeneralMultibrot.ActualGateDistinctCenters

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualHybridAttachmentInjection
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualExcludedClosedPieces
noncomputable section
namespace GeneralMultibrot.ActualGateRawIntersection
set_option maxHeartbeats 2000000

theorem actual_continuous_fixed_height_angle {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {t:ℝ} (ht:0<t):Continuous (fun θ:ℝ=>physicalStrip hd c (t,θ)) := by
  apply continuousOn_univ.mp
  apply (continuousOn_physicalStrip hd hc).comp ((continuous_const : Continuous fun _ : ℝ=>t).prodMk continuous_id).continuousOn
  intro z hz
  exact ht

/-- If a positive point of one old landed ray belongs to a closed
excluded pair side, its entire landed old star has its center there.
The old star is either the boundary mark itself or disjoint from the
entire pair, so it cannot change sides. -/
theorem actual_old_center_in_closed_excluded_of_ray_point {d:ℕ} (hd:2≤d) {c x b:ℂ}
    (hc:c∈multibrotSet d) {A B θ:ℝ} {t:ℝ} (ht:0<t)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hθ:θ∈landingAngles d hd c x)
    (hz:physicalStrip hd c (t,θ)∈(inside hd c b A B)ᶜ) :
    x∈(inside hd c b A B)ᶜ := by
  let U:=inside hd c b A B
  let G:=cut hd c b A B
  have hAL:Tendsto (fun s=>physicalStrip hd c (s,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun s=>physicalStrip hd c (s,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hbG:b∈G:=by
    have h:b∈filledJuliaSet d c∩G:=hLine.2.symm ▸ (show b∈({b}:Set ℂ) from rfl)
    exact h.2
  by_cases h:x=b
  · subst x
    exact fun hb=>connectedComponentIn_subset _ _ hb hbG
  · have hStar:star d hd c x⊆Gᶜ:=fun z hzS hzG=>
      disjoint_left.1 (star_disjoint hd hc h) hzS ((union_subset (ray_sub_star hd hA) (ray_sub_star hd hB)) hzG)
    have hxS:x∈star d hd c x:=
      star_center_mem ⟨phaseAngle θ,norm_phaseAngle θ,hθ⟩
    have hRay:physicalStrip hd c (t,θ)∈star d hd c x:=by
      apply ray_sub_star hd hθ
      exact ⟨t,ht.le,by simp [completedRay,extendLanding,ht]⟩
    intro hx
    have hU:U=connectedComponentIn Gᶜ x:=connectedComponentIn_eq hx
    have e:physicalStrip hd c (t,θ)∈connectedComponentIn Gᶜ x:=
      (star_preconnected hd hc).subset_connectedComponentIn hxS hStar hRay
    rw [←hU] at e
    exact hz e

/-- A true old gate between distinct centers contains positive
exterior material of the marked raw source at EVERY sufficiently
small cap height. This is the actual finite obstruction in AL6.5. -/
theorem actual_old_gate_meets_raw_source {d m:ℕ} (hd:2≤d) {c y x x':ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} {C W Bush:Set ℂ}
    (M:MarkedStrip hd c m y A B H C W)
    {A0 B0 t:ℝ} (hAB0:A0<B0) (ht:0<t) (htH:t<H/(d:ℝ)^m)
    (hAx:A0∈landingAngles d hd c x) (hBx:B0∈landingAngles d hd c x')
    (hBush:Bush⊆C) (hAvoid:∀r,M.x r∉Bush)
    (hNoBypass:∀D:Set ℂ,IsPreconnected D→D⊆filledJuliaSet d c\Bush→x∈D→x'∉D) :
    ∃θ∈Ioo A0 B0,physicalStrip hd c (t,θ)∈W := by
  classical
  let γ:=fun θ:ℝ=>physicalStrip hd c (t,θ)
  let R:=γ '' Ioo A0 B0
  let D:=fun r:Fin d=>(inside hd c (M.x r) (M.L r) (M.R r))ᶜ
  have hγ:=actual_continuous_fixed_height_angle hd hc ht
  have hR:IsPreconnected R:=isPreconnected_Ioo.image _ hγ.continuousOn
  have hRne:R.Nonempty:=⟨γ ((A0+B0)/2),⟨_,⟨by linarith,by linarith⟩,rfl⟩⟩
  have hDcl(r:Fin d):IsClosed (D r):=by
    have h:=M.pair_gap r
    have hL:Tendsto (fun t=>physicalStrip hd c (t,M.L r)) (𝓝[>] 0) (𝓝 (M.x r)):=by simp only [physicalStrip_eq_angle_ray];exact h.1.1
    have hR':Tendsto (fun t=>physicalStrip hd c (t,M.R r)) (𝓝[>] 0) (𝓝 (M.x r)):=by simp only [physicalStrip_eq_angle_ray];exact h.1.2.1
    exact (dynamical_ray_pair_two_components hd hc h.1.2.2.1 h.2 hL hR').1.isClosed_compl
  have hDdis:=actual_raw_closed_excluded_disjoint hd hc M
  by_contra hNone
  have hCov:R⊆⋃r,D r:=by
    rintro w ⟨θ,hθ,rfl⟩
    by_contra hNo
    apply hNone
    refine ⟨θ,hθ,?_⟩
    rw [M.exact_source]
    refine ⟨?_,mem_iInter.2 (fun r=>?_ )⟩
    · change greenPotential d c (physicalStrip hd c (t,θ))<H/(d:ℝ)^m
      rw [physicalStrip_green hd hc ht];exact htH
    · by_contra h
      exact hNo (mem_iUnion.2 ⟨r,h⟩)
  obtain ⟨r,hr⟩:=finite_disjoint_closed_cover_one hDcl hDdis hR hRne hCov
  have hEnd(s:ℝ)(hs:s=A0∨s=B0):γ s∈D r:=by
    have hcl:s∈closure (Ioo A0 B0):=by
      rw [closure_Ioo hAB0.ne]
      rcases hs with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
    exact closure_minimal hr (hDcl r) (mem_closure_image hγ.continuousAt hcl)
  have h:=M.pair_gap r
  have hxD:x∈D r:=actual_old_center_in_closed_excluded_of_ray_point hd hc ht h.1.1 h.1.2.1 hAx (hEnd A0 (Or.inl rfl))
  have hx'D:x'∈D r:=actual_old_center_in_closed_excluded_of_ray_point hd hc ht h.1.1 h.1.2.1 hBx (hEnd B0 (Or.inr rfl))
  have hKx:x∈filledJuliaSet d c:=
    (isClosed_filledJuliaSet hd c).frontier_subset (landing_mem_boundary hd (globalChart d hd) hc (norm_phaseAngle A0) hAx)
  have hKx':x'∈filledJuliaSet d c:=
    (isClosed_filledJuliaSet hd c).frontier_subset (landing_mem_boundary hd (globalChart d hd) hc (norm_phaseAngle B0) hBx)
  have hConn:IsPreconnected (filledJuliaSet d c∩D r):=
    actual_excluded_closed_piece_connected hd hc h.1.2.2.1 h.2 h.1.1 h.1.2.1
  have hDis:filledJuliaSet d c∩D r⊆filledJuliaSet d c\Bush:=by
    rintro z ⟨hz,hzD⟩
    refine ⟨hz,?_⟩
    intro hB
    have hP:z∈C\{M.x r}:=⟨hBush hB,by intro e;exact hAvoid r (e ▸ hB)⟩
    exact hzD (M.puncture_inward r hP)
  exact hNoBypass _ hConn hDis ⟨hKx,hxD⟩ ⟨hKx',hx'D⟩

end GeneralMultibrot.ActualGateRawIntersection
