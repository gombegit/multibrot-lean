/- Exact actual boundary vertices of every finite center cap:
the phase Fatou disk is the entire selected inverse trace over itself
by the checked marked-fiber uniqueness. Local isolation of a regular
physical Jordan boundary then forces every selected vertex preimage
onto that phase closure, where the true degree-d power map identifies
exactly the d^l fixed-root directions. -/
module
public import GeneralMultibrot.UnboundedCenterCapComponent
public import GeneralMultibrot.ActualCompletedBoundaryLifts

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedCenterCapComponent
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.ActualCompletedBoundaryLifts
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.UnboundedCenterCapBoundary
set_option maxHeartbeats 2200000

lemma component_closure_regular_trace {d m:ℕ} (c:ℂ) {V:Set ℂ}
    (hVo:IsOpen V) (a:ℂ) :
    closure (connectedComponentIn (((criticalIter d c)^[m])⁻¹' V) a) ∩
      (((criticalIter d c)^[m])⁻¹' V) ⊆
      connectedComponentIn (((criticalIter d c)^[m])⁻¹' V) a:=by
  let R:=((criticalIter d c)^[m])⁻¹' V
  have hRo:IsOpen R:=hVo.preimage (return_continuous d c m)
  have h:closure (connectedComponentIn R a)⊆connectedComponentIn R a∪Rᶜ:=by
    simpa only [compl_compl] using CutTopology.closure_comp hRo.isClosed_compl a
  exact fun z hz=>(h hz.1).resolve_right (fun hC=>hC hz.2)

lemma component_preimage_compact {d m:ℕ} (hd:2≤d) (c:ℂ) {V:Set ℂ}
    (hVo:IsOpen V) (hVb:Bornology.IsBounded V) (a:ℂ)
    {K:Set ℂ} (hK:IsCompact K) (hKV:K⊆V):
    IsCompact (connectedComponentIn (((criticalIter d c)^[m])⁻¹' V) a ∩
      ((criticalIter d c)^[m])⁻¹' K):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[m]
  let U:=connectedComponentIn (F⁻¹' V) a
  have hu:Bornology.IsBounded U:=(iterate_preimage_bounded hd c m hVb).subset (connectedComponentIn_subset _ _)
  have hUcl:IsCompact (closure U):=hu.isCompact_closure
  have hEq:U∩F⁻¹' K=closure U∩F⁻¹' K:=by
    apply subset_antisymm (inter_subset_inter_left _ subset_closure)
    rintro z ⟨hz,hzk⟩
    exact ⟨component_closure_regular_trace c hVo a ⟨hz,hKV hzk⟩,hzk⟩
  change IsCompact (U∩F⁻¹' K)
  rw [hEq]
  exact hUcl.inter_right (hK.isClosed.preimage (return_continuous d c m))

lemma iterate_preimage_interior_filled {d:ℕ} (hd:2≤d) (c:ℂ) (m:ℕ):
    ((criticalIter d c)^[m])⁻¹' interior (filledJuliaSet d c)=interior (filledJuliaSet d c):=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [iterate_succ',preimage_comp,preimage_interior_filled hd c,ih]

/-- Entire actual selected inverse trace over the original Fatou
phase is precisely that phase, independently of cap depth l. -/
theorem actual_cap_trace_eq {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p) (l:ℕ) {V:Set ℂ}
    (hVo:IsOpen V) (hVb:Bornology.IsBounded V) (hVf:IsPreconnected Vᶜ)
    (hB:G.H j '' ball 0 1⊆V)
    (hOnly:∀ z∈centerMarks d c,z∈V→z=orbitPoint d c 0 j):
    let F:= (criticalIter d c)^[l*p]
    let a:=orbitPoint d c 0 j
    let U:=connectedComponentIn (F⁻¹' V) a
    let B:=fatouComponent d c a
    B⊆U ∧ U∩F⁻¹' B=B:=by
  dsimp only
  let F:ℂ→ℂ:=(criticalIter d c)^[l*p]
  let a:=orbitPoint d c 0 j
  let U:=connectedComponentIn (F⁻¹' V) a
  let B:=fatouComponent d c a
  obtain ⟨C,hC⟩:=G.chart j hj.le
  have h0:G.H j 0=a:=by rw [hC,C.base];rfl
  have hG:BijOn (G.H j) (ball 0 1) B:=hC.symm ▸ C.bijInner
  have hEq:G.H j '' ball 0 1=B:=hG.image_eq
  have haB:a∈B:=h0 ▸ hG.mapsTo (mem_ball_self one_pos)
  have hBV:B⊆V:=hEq ▸ hB
  have hRet:∀ b∈ball (0:ℂ) 1,F (G.H j b)=G.H j (b^(d^l)):=fun b hb=>
    actual_phase_power_return hd hc G hj l (mem_ball_zero_iff.mp hb).le
  have hFix:F a=a:=by rw [←h0,hRet _ (mem_ball_self one_pos),zero_pow (by positivity)]
  have hFB:MapsTo F B B:=by
    intro z hz
    obtain ⟨b,hb,rfl⟩:=hG.surjOn hz
    rw [hRet b hb]
    apply hG.mapsTo
    rw [mem_ball_zero_iff,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hb) (by positivity)
  have hBc:IsPreconnected B:=isPreconnected_connectedComponentIn
  have hBo:IsOpen B:=fatouComponent_isOpen d c a
  have hUo:IsOpen U:=(hVo.preimage (return_continuous d c (l*p))).connectedComponentIn
  have haM:a∈centerMarks d c:=⟨j,rfl⟩
  have haV:F a∈V:=by rw [hFix];exact hBV haB
  have haU:a∈U:=mem_connectedComponentIn haV
  have hBU:B⊆U:=hBc.subset_connectedComponentIn haB (fun z hz=>hBV (hFB hz))
  have hUnique:∀ z∈U,F z=F a→z=a:=
    (marked_component_unique hd hVo hVb hVf (l*p) haM haV
      (fun z hz hzV=>(hOnly z hz hzV).trans hFix.symm)).1
  have hCon:IsPreconnected (U∩F⁻¹' B):=
    proper_preimage_connected_of_one_fiber (return_continuous d c _) (iterate_isOpenMap hd c _)
      hUo (fun _ hK hKV=>component_preimage_compact hd c hVo hVb a hK hKV)
      haU hUnique hBo hBc hBV (hFB haB)
  refine ⟨hBU,subset_antisymm ?_ (fun z hz=>⟨hBU hz,hFB hz⟩)⟩
  have haTr:a∈U∩F⁻¹' B:=⟨haU,hFB haB⟩
  have hTr:U∩F⁻¹' B⊆interior (filledJuliaSet d c):=by
    rintro z ⟨_,hz⟩
    have hzI:F z∈interior (filledJuliaSet d c):=connectedComponentIn_subset _ _ hz
    exact (iterate_preimage_interior_filled hd c (l*p)) ▸ (show z∈F⁻¹' interior (filledJuliaSet d c) from hzI)
  exact hCon.subset_connectedComponentIn haTr hTr

/-- Exact d^l boundary vertices of the selected physical center cap.
The regular target trace is supplied by the verified actual Jordan
cap theorem; no extra degree or preimage-label premise is used. -/
theorem actual_center_cap_vertices {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p) (l:ℕ) {V:Set ℂ}
    (hVo:IsOpen V) (hVb:Bornology.IsBounded V) (hVf:IsPreconnected Vᶜ)
    (hTrace:TraceConnected V)
    (hB:G.H j '' ball 0 1⊆V)
    (hOnly:∀ z∈centerMarks d c,z∈V→z=orbitPoint d c 0 j)
    (hAvoid:Disjoint (frontier V) (centerMarks d c))
    (hq:G.H j 1∈frontier V):
    let F:=(criticalIter d c)^[l*p]
    let U:=connectedComponentIn (F⁻¹' V) (orbitPoint d c 0 j)
    {z:ℂ|z∈closure U∧F z=G.H j 1}=G.H j '' {ζ:ℂ|ζ^(d^l)=1}:=by
  dsimp only
  let F:ℂ→ℂ:=(criticalIter d c)^[l*p]
  let a:=orbitPoint d c 0 j
  let U:=connectedComponentIn (F⁻¹' V) a
  let B:=fatouComponent d c a
  let q:=G.H j 1
  obtain ⟨C,hC⟩:=G.chart j hj.le
  have hG:BijOn (G.H j) (ball 0 1) B:=hC.symm ▸ C.bijInner
  have hGcl:BijOn (G.H j) (closedBall 0 1) (closure B):=hC.symm ▸ C.bijClosed
  have hBV:B⊆V:=hG.image_eq ▸ hB
  have hqB:q∈closure B:=hGcl.mapsTo (by simp [mem_closedBall_zero_iff])
  obtain ⟨hBU,hEq⟩:=actual_cap_trace_eq hd hc G hj l hVo hVb hVf hB hOnly
  change U∩F⁻¹' B=B at hEq
  have hReg:∀ z,F z∈frontier V→deriv F z≠0:=boundary_regular_of_postcritical_avoidance hd c
    (fun i _ _=>fun hi=>Set.disjoint_left.mp hAvoid hi ⟨i,rfl⟩)
  obtain ⟨O,hOo,hCl,hIso⟩:=any_preimage_component_isolated hd c hVo hTrace a hReg
  have hOpenF:=iterate_isOpenMap hd c (l*p)
  ext z;constructor
  · rintro ⟨hzU,hzq⟩
    change F z=q at hzq
    have hzO:z∈O:=hCl hzU
    have hzB:z∈closure B:=by
      apply _root_.mem_closure_iff.mpr
      intro N hNo hzN
      let T:=F '' (O∩N)
      have hTo:IsOpen T:=hOpenF _ (hOo.inter hNo)
      have hqT:q∈T:=by rw [←hzq];exact mem_image_of_mem F ⟨hzO,hzN⟩
      obtain ⟨w,hwT,hwB⟩:=_root_.mem_closure_iff.mp hqB T hTo hqT
      obtain ⟨u,⟨huO,huN⟩,rfl⟩:=hwT
      have huV:F u∈V:=hBV hwB
      have huCl: u∈closure U:=hIso u huO (subset_closure huV)
      have huU:u∈U:=component_closure_regular_trace c hVo a ⟨huCl,huV⟩
      refine ⟨u,huN,?_⟩
      rw [←hEq];exact ⟨huU,hwB⟩
    obtain ⟨ζ,hζ,hGζ⟩:=hGcl.surjOn hzB
    have hζPow:ζ^(d^l)=1:=by
      have hpow:ζ^(d^l)∈closedBall (0:ℂ) 1:=by
        rw [mem_closedBall_zero_iff,norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hζ)
      apply hGcl.injOn hpow (by simp [mem_closedBall_zero_iff])
      rw [←actual_phase_power_return hd hc G hj l (mem_closedBall_zero_iff.mp hζ),hGζ]
      exact hzq
    exact ⟨ζ,hζPow,hGζ⟩
  · rintro ⟨ζ,hζ,rfl⟩
    have hζN:‖ζ‖=1:=Complex.norm_eq_one_of_pow_eq_one hζ (by positivity)
    have hζD:ζ∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.mpr hζN.le
    refine ⟨closure_mono hBU (hGcl.mapsTo hζD),?_⟩
    rw [actual_phase_power_return hd hc G hj l hζN.le,hζ]

end GeneralMultibrot.UnboundedCenterCapBoundary
