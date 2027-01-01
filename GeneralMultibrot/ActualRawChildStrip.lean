/-
Private general-degree Multibrot.
Actual child phase capture, exact d boundary vertices and paired
ray lifts retained together; every punctured whole child phase
lies in each corresponding inward raw-strip side.
-/
module
public import GeneralMultibrot.ActualRawPhaseCapture
public import GeneralMultibrot.ActualRawStripMarkedLift
public import GeneralMultibrot.ActualLittleConnected
public import GeneralMultibrot.ActualOldAttachmentTransport

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualArbitraryChildPhaseNoncut
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRawBoundaryPairs
open GeneralMultibrot.ActualBoundaryFiberCount GeneralMultibrot.ActualCompletedBoundaryLifts
open GeneralMultibrot.ActualRawStripExactSides GeneralMultibrot.ActualRawStripMarkedLift
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualInverseSectorEveryVertex GeneralMultibrot.ActualOldAttachmentTransport
noncomputable section
namespace GeneralMultibrot.ActualRawChildStrip
set_option maxHeartbeats 2200000

/-- At every genuine critical-value-phase residue, the selected raw
boundary fiber is EXACTLY the true little phase fiber. All actual
paired phase powers are retained. Thus the marked vertices are not
arbitrary roots in the global plane and every other point of the
little phase is in the inward side of each pair. -/
theorem actual_child_phase_raw_strip {d n i:ℕ} (hd:2≤d) (hn:0<n) (hi:i<n)
    {c q a:ℂ} (hc:c∈multibrotSet d) (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀ k:ℕ,0<k→k<n→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L) (hq:q∈criticalIter d c '' littleFill L)
    (hNC:IsPreconnected ((criticalIter d c '' littleFill L)\{q}))
    {A B H:ℝ} (hAB:A<B) (hB1:B<A+1) (hH:0<H)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q))
    (hReg:q∉criticalValueSet d c (n-i))
    (hcV:c∈sectorBelow hd c A B H q)
    (haC:a∈((criticalIter d c)^[i+1] '' littleFill L))
    (ha:(criticalIter d c)^[n-i] a∈sectorBelow hd c A B H q)
    (hAvoid:∀ z∈connectedComponentIn (((criticalIter d c)^[n-i])⁻¹' (sectorBelow hd c A B H q)) a,
      ∀ k<n-i-1,(criticalIter d c)^[k] z≠0) :
    let C:=(criticalIter d c)^[i+1] '' littleFill L
    let V:=sectorBelow hd c A B H q
    let W:=connectedComponentIn (((criticalIter d c)^[n-i])⁻¹' V) a
    C⊆closure W∧
    ∃ x:Fin d→ℂ,∃ P Q:Fin d→ℝ,Injective x∧
      range x={z|z∈closure W∧(criticalIter d c)^[n-i] z=q}∧
      range x={z|z∈C∧(criticalIter d c)^[n-i] z=q}∧
      (∀j,P j<Q j∧Q j<P j+1∧P j∈landingAngles d hd c (x j)∧Q j∈landingAngles d hd c (x j))∧
      (∀j,((phaseAngle (P j))^(d^(n-i))=phaseAngle A∧(phaseAngle (Q j))^(d^(n-i))=phaseAngle B)∨
          ((phaseAngle (P j))^(d^(n-i))=phaseAngle B∧(phaseAngle (Q j))^(d^(n-i))=phaseAngle A))∧
      W={z|greenPotential d c z<H/(d:ℝ)^(n-i)}∩⋂ j,inside hd c (x j) (P j) (Q j)∧
      Pairwise (fun j k=>Disjoint (outside hd c (x j) (P j) (Q j)) (outside hd c (x k) (P k) (Q k)))∧
      (∀j,C\{x j}⊆inside hd c (x j) (P j) (Q j)) := by
  dsimp only
  let f:=criticalIter d c
  let K:=littleFill L
  let K1:=f '' K
  let C:=f^[i+1] '' K
  let V:=sectorBelow hd c A B H q
  let F:=f^[n-i]
  let W:=connectedComponentIn (F⁻¹' V) a
  have hN:0<n-i:=Nat.sub_pos_of_lt hi
  have hKglob:K⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  have hGlobal:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro z hz
    have e:z∈f⁻¹' filledJuliaSet d c:=by change z∈criticalIter d c⁻¹' filledJuliaSet d c;rw [preimage_filledJuliaSet hd];exact hz
    exact e
  have hK1glob:K1⊆filledJuliaSet d c:=image_subset_iff.mpr (hGlobal.comp hKglob)
  have hCglob:C⊆filledJuliaSet d c:=image_subset_iff.mpr ((hGlobal.iterate (i+1)).comp hKglob)
  have hcK1:c∈K1:=⟨0,h0,criticalIter_zero (by omega:d>0) c⟩
  have hK1:=actual_little_phase_truncated_incidence hd hc hAB hB1 hH hA hB hcK1 hK1glob hNC hcV
  have hCconn:IsPreconnected C:=(actual_littleFill_connected hd hn L hU hVb hVf hSkip h0).isPreconnected.image _
    (return_continuous d c (i+1)).continuousOn
  have hFimg:F '' C=K1:=by
    change (f^[n-i]) '' (f^[i+1] '' K)=f '' K
    have hImgComp(g h:ℂ→ℂ)(S:Set ℂ):g '' (h '' S)=(g∘h) '' S:=by
      ext z;constructor
      · rintro ⟨u,⟨w,hw,rfl⟩,rfl⟩;exact ⟨w,hw,rfl⟩
      · rintro ⟨w,hw,rfl⟩;exact ⟨h w,⟨w,hw,rfl⟩,rfl⟩
    have e:(f^[n-i])∘(f^[i+1])=f∘(f^[n]):=by
      funext z
      change f^[n-i] (f^[i+1] z)=f (f^[n] z)
      rw [←iterate_add_apply,show n-i+(i+1)=n+1 by omega,iterate_succ_apply']
    rw [hImgComp (f^[n-i]) (f^[i+1]) K,e,←hImgComp f (f^[n]) K]
    change f '' ((criticalIter d c)^[n] '' littleFill L)=f '' K
    rw [actual_return_image_little_fill hd L hU hVc hVb h0]
  have hCapture:C⊆closure W:=actual_phase_captured_in_raw_strip hd hc hAB hB1 hH hA hB hReg hCconn haC
    (fun z hz=>by rw [←hFimg];exact mem_image_of_mem F hz) hK1.2 ha
  have hqne:q≠c:=by
    intro e
    have hqCut:q∈actualClosedRay hd c A q∪actualClosedRay hd c B q:=Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
    have hcCut:c∈actualClosedRay hd c A q∪actualClosedRay hd c B q:=
      Eq.mp (congrArg (fun w:ℂ=>w∈actualClosedRay hd c A q∪actualClosedRay hd c B q) e) hqCut
    exact connectedComponentIn_subset _ _ hcV.1 hcCut
  have hCF:=actual_value_phase_fill_fiber_natCard hd hn hi L hU hVc hVb hVf hSkip h0 hq hqne
  have hVJ:=actual_truncated_sector_jordan_domain hd hc hH hAB hB1 hA hB
  have hR:=value_phase_boundary_fiber_natCard hd c hN hVJ.isOpen hVJ.isConnected.isPreconnected hVJ.isBounded
    (jordan_compl_preconnected hVJ) hcV ha hAvoid (hK1.2 hq) hReg hVJ.isPreconnectedApproachAt
  have hFiber:=actual_raw_boundary_fiber_eq_true_phase hd hCapture hCF hR
  obtain ⟨x,P,Q,hInj,hRange,hAng,hPow,hEqW,hDis⟩:=actual_value_strip_inward_excluded_marked hd hN hc hH hAB hB1 hA hB hReg hcV ha hAvoid
  have hxC(j:Fin d):x j∈C:=by
    have e:x j∈range x:=mem_range_self j
    rw [hRange,←hFiber] at e
    exact e.1
  refine ⟨hCapture,x,P,Q,hInj,hRange,hRange.trans hFiber.symm,hAng,hPow,hEqW,hDis,?_⟩
  intro j z hz
  obtain ⟨hPQ,hQ1,hP,hQ⟩:=hAng j
  have hPL:Tendsto (fun t=>physicalStrip hd c (t,P j)) (𝓝[>] 0) (𝓝 (x j)):=by simp only [physicalStrip_eq_angle_ray];exact hP
  have hQL:Tendsto (fun t=>physicalStrip hd c (t,Q j)) (𝓝[>] 0) (𝓝 (x j)):=by simp only [physicalStrip_eq_angle_ray];exact hQ
  have hLine:=actual_closed_pair_line hd hc hPL hQL
  have hWin:W⊆inside hd c (x j) (P j) (Q j):=by
    rw [show W={z|greenPotential d c z<H/(d:ℝ)^(n-i)}∩⋂ j,inside hd c (x j) (P j) (Q j) from hEqW]
    exact fun z hz=>mem_iInter.1 hz.2 j
  have hzCl:=closure_mono hWin (hCapture hz.1)
  have hzCut:z∉cut hd c (x j) (P j) (Q j):=by
    intro h
    have e:z∈filledJuliaSet d c∩cut hd c (x j) (P j) (Q j):=⟨hCglob hz.1,h⟩
    change z∈filledJuliaSet d c∩(actualClosedRay hd c (P j) (x j)∪actualClosedRay hd c (Q j) (x j)) at e
    rw [hLine.2] at e
    exact hz.2 e
  exact (CutTopology.closure_comp hLine.1 _ hzCl).resolve_right hzCut

end GeneralMultibrot.ActualRawChildStrip
