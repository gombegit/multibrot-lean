/-
Actual narrow-copy survivor transfer from one genuine fixed marked
anchor. This is a degree-neutral replacement for the quadratic
two-interval Deep argument. All selected boundary roots are handled
through the complete actual cap preimage, with no ray count assumption.
-/
module
public import GeneralMultibrot.ActualWakeNarrowCopyReturn
public import GeneralMultibrot.ActualOldGateArc

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex TauCeti
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualWakeNarrowCopyReturn
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualOldGateArc GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualNarrowChildAnchor
set_option maxHeartbeats 1800000

theorem actual_cap_frontier_meets_filled_only_at_mark {d:ℕ}(hd:2≤d){c y:ℂ}
    (hc:c∈multibrotSet d){A B H:ℝ}(hH:0<H)(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y):
    frontier (sectorBelow hd c A B H y)∩filledJuliaSet d c⊆{y}:=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  intro z hz
  have hzJ:z∈capJordan hd c A B H y:=
    (actual_truncated_sector_frontier_eq hd hc hH hAB hB1 hAL hBL) ▸ hz.1
  rw [capJordan_eq_three_arcs hd c hH hAB] at hzJ
  rcases hzJ with (hzR|⟨⟨t,θ⟩,⟨ht,hθ⟩,he⟩)|hzR
  · have he:z∈filledJuliaSet d c∩(actualClosedRay hd c A y∪actualClosedRay hd c B y):=
      ⟨hz.2,Or.inl (image_mono Icc_subset_Ici_self hzR)⟩
    rwa [hLine.2] at he
  · have hp:greenPotential d c z=H:=by
      rw [←he,physicalStrip_green hd hc (show 0<t from by change t=H at ht;rwa [ht])]
      exact ht
    rw [greenPotential_zero_of_mem_filled hd hz.2] at hp
    exact (hH.ne' hp.symm).elim
  · have he:z∈filledJuliaSet d c∩(actualClosedRay hd c A y∪actualClosedRay hd c B y):=
      ⟨hz.2,Or.inr (image_mono Icc_subset_Ici_self hzR)⟩
    rwa [hLine.2] at he

theorem actual_narrow_boundary_maps_to_mark {d n:ℕ}(hd:2≤d){c y:ℂ}
    (hc:c∈multibrotSet d){A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    {z:ℂ}(hz:z∈frontier (narrowPuzzle hd c n A B))(hzK:z∈filledJuliaSet d c):
    (criticalIter d c)^[n] z=y:=by
  let F:=(criticalIter d c)^[n]
  let D:=sectorBelow hd c A B 1 y
  let W:=narrowPuzzle hd c n A B
  have hW:W=connectedComponentIn (F⁻¹' D) (narrowSample hd c n A B):=
    actual_narrow_puzzle_eq_raw_component hd hc hAB hB1 hA hB hAP
  have hDo:IsOpen D:=(actual_truncated_sector_jordan_domain hd hc one_pos hAB hB1
    (by simp only [physicalStrip_eq_angle_ray];exact hA) (by simp only [physicalStrip_eq_angle_ray];exact hB)).isOpen
  have hFo:Continuous F:=return_continuous d c n
  have hPre:IsOpen (F⁻¹' D):=hDo.preimage hFo
  have hWo:IsOpen W:=hW.symm ▸ hPre.connectedComponentIn
  have hWsub:W⊆F⁻¹' D:=hW.symm ▸ connectedComponentIn_subset _ _
  have hz':z∈closure W:=hz.1
  have hzD:F z∈closure D:=closure_mono (by rintro _ ⟨w,hw,rfl⟩;exact hWsub hw)
    (image_closure_subset_closure_image hFo ⟨z,hz',rfl⟩)
  have hzNot:F z∉D:=by
    intro h
    have hcl:closure W⊆W∪(F⁻¹' D)ᶜ:=by
      rw [hW]
      simpa only [compl_compl] using CutTopology.closure_comp hPre.isClosed_compl (narrowSample hd c n A B)
    exact hz.2 (hWo.interior_eq.symm ▸ (hcl hz').resolve_right (fun hh=>hh h))
  have hFK:∀k:ℕ,MapsTo ((criticalIter d c)^[k]) (filledJuliaSet d c) (filledJuliaSet d c):=by
    have hStep:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=by
      intro w hw
      change w∈criticalIter d c ⁻¹' filledJuliaSet d c
      rwa [preimage_filledJuliaSet hd]
    exact hStep.iterate
  have hh:F z∈frontier D∩filledJuliaSet d c:=
    ⟨⟨hzD,by simpa only [hDo.interior_eq] using hzNot⟩,hFK n hzK⟩
  exact mem_singleton_iff.1 (actual_cap_frontier_meets_filled_only_at_mark hd hc one_pos hAB hB1 hA hB hh)

theorem actual_narrow_child_anchor_traps_all_old_returns {d n q:ℕ}(hd:2≤d)(hq:0<q){c y v:ℂ}
    (hc:c∈multibrotSet d){A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hy:orbitPoint d c y n=y)(hv:orbitPoint d c v n=v)
    {K:Set ℂ}(hK:IsPreconnected K)(hKK:K⊆filledJuliaSet d c)(hcK:c∈K)(hvK:v∈K)
    (hyK:y∉K)(hvW:v∈narrowPuzzle hd c n A B)
    (hRet:MapsTo ((criticalIter d c)^[n*q]) K K):
    ∀j:ℕ,((criticalIter d c)^[n])^[j] '' K⊆narrowPuzzle hd c n A B:=by
  let F:=(criticalIter d c)^[n]
  let W:=narrowPuzzle hd c n A B
  let D:=sectorBelow hd c A B 1 y
  have hWo:IsOpen W:=by
    rw [show W=connectedComponentIn (F⁻¹' D) (narrowSample hd c n A B) from
      actual_narrow_puzzle_eq_raw_component hd hc hAB hB1 hA hB hAP]
    have hDo:IsOpen D:=(actual_truncated_sector_jordan_domain hd hc one_pos hAB hB1
      (by simp only [physicalStrip_eq_angle_ray];exact hA) (by simp only [physicalStrip_eq_angle_ray];exact hB)).isOpen
    exact (hDo.preimage (return_continuous d c n)).connectedComponentIn
  have hFK:MapsTo F (filledJuliaSet d c) (filledJuliaSet d c):=by
    have hStep:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=by
      intro w hw
      change w∈criticalIter d c ⁻¹' filledJuliaSet d c
      rwa [preimage_filledJuliaSet hd]
    exact hStep.iterate n
  have hFv:∀j:ℕ,F^[j] v=v:=(show IsFixedPt F v from hv).iterate
  have hFy:∀j:ℕ,F^[j] y=y:=(show IsFixedPt F y from hy).iterate
  have hFq:MapsTo (F^[q]) K K:=by
    rw [←iterate_mul]
    exact hRet
  intro j x hx
  let C:=F^[j] '' K
  have hxC:x∈C:=hx
  by_contra hxW
  have hC:IsPreconnected C:=hK.image _ (((return_continuous d c n).iterate j)).continuousOn
  have hvC:v∈C:=⟨v,hvK,hFv j⟩
  obtain ⟨w,hwC,hwFr⟩:=hC.inter_frontier_nonempty ⟨v,hvC,hvW⟩ ⟨x,hxC,hxW⟩
  obtain ⟨z,hz,hzw⟩:=hwC
  have hwK:w∈filledJuliaSet d c:=hzw ▸ ((hFK.iterate j) (hKK hz))
  have hwy:F w=y:=actual_narrow_boundary_maps_to_mark hd hc hAB hB1 hA hB hAP hwFr hwK
  have hzY:F^[j+1] z=y:=by rw [iterate_succ_apply',hzw];exact hwy
  let k:=q*(j+1)-(j+1)
  have hqj:j+1≤q*(j+1):=by
    simpa using Nat.mul_le_mul_right (j+1) (show 1≤q by omega)
  have he:k+(j+1)=q*(j+1):=Nat.sub_add_cancel hqj
  have hh:F^[q*(j+1)] z=y:=by rw [←he,iterate_add_apply,hzY,hFy]
  have hY:y∈K:=by
    rw [←hh,iterate_mul]
    exact (hFq.iterate (j+1)) hz
  exact hyK hY

end GeneralMultibrot.ActualNarrowChildAnchor
