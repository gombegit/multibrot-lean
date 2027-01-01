/- Actual satellite-center boundary marking for precisely the
characteristic cap used in the short-loop and Motion123 proofs. -/
module
public import GeneralMultibrot.UnboundedActualCenterCurveLabel
public import GeneralMultibrot.UnboundedActualFrameCharacteristicCap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualCenterCurveLabel
open GeneralMultibrot.UnboundedActualCenterCapChart GeneralMultibrot.UnboundedActualCapJordanPower
open GeneralMultibrot.UnboundedActualFrameCharacteristicCap
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualOldGateArc
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterContactDynamics
namespace GeneralMultibrot.UnboundedActualCharacteristicCapCurve
set_option maxHeartbeats 2200000

/-- Use the exact characteristic pair and postcritical exclusion
already proved for the physical center. No further chart or marking
hypothesis enters this wrapper. -/
theorem actual_center_characteristic_cap_curve {d n:ℕ}(hd:2≤d){c:ℂ}
    (hc:IsCenter d c n)(hn:2≤n)(G:MarkedPhaseFamily d n c)
    (hContact:(phaseContacts d c n 0).Nonempty)
    (hMark:G.H 1 1∈phaseContacts d c n 1)(l:ℕ):
    ∃ A B:ℝ,A<B∧B<A+1 ∧
      Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 (G.H 1 1))∧
      Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 (G.H 1 1))∧
      (phaseAngle A)^(d^n)=phaseAngle A∧(phaseAngle B)^(d^n)=phaseAngle B∧
      let V:=sectorBelow hd c A B 1 (G.H 1 1)
      let U:=connectedComponentIn (((criticalIter d c)^[l*n])⁻¹' V) (orbitPoint d c 0 1)
      Nonempty (ClosedPowerChart U V ((criticalIter d c)^[l*n]) (orbitPoint d c 0 1) (d^l))∧
      ∃ J:ℝ→ℂ,∃ T:Set ℝ,CenterCurve hd c (l*n) A B (G.H 1 1) U J T:=by
  obtain ⟨A,B,hAB,hB1,hA,hB,hAP,hBP,_,_,hVo,hVb,hBV,hOnly,hAvoid⟩:=
    actual_frame_characteristic_cap hd hn hc hContact G hMark
  let q:=G.H 1 1
  let V:=sectorBelow hd c A B 1 q
  have hVJ:TauCeti.IsJordanDomain V:=actual_truncated_sector_jordan_domain hd hc.mem_multibrotSet one_pos hAB hB1 hA hB
  have hqF:q∈frontier V:=by
    change q∈frontier (_∩{z|greenPotential d c z<1})
    rw [actual_truncated_sector_frontier_eq hd hc.mem_multibrotSet one_pos hAB hB1 hA hB,
      capJordan_eq_three_arcs hd c (q:=q) one_pos hAB]
    exact Or.inl (Or.inl ⟨0,by simp,by simp [completedRay,extendLanding]⟩)
  have hqK:q∈filledJuliaSet d c:=by
    have hCl:closure (phaseFatou d c 1)⊆filledJuliaSet d c:=
      closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c)
    exact hCl hMark.1
  have hC:=actual_center_closed_cap_chart hd hc G (show 1<n by omega) l hVJ hBV hOnly hAvoid hqF
  obtain ⟨C⟩:=hC
  have hGreen:greenPotential d c q=0:=greenPotential_zero_of_mem_filled hd hqK
  refine ⟨A,B,hAB,hB1,hA,hB,hAP,hBP,⟨C⟩,?_⟩
  exact actual_center_curve_from_chart hd hc.mem_multibrotSet (l*n) (d^l)
    (pow_pos (by omega) _) hAB hB1 hA hB hGreen C

end GeneralMultibrot.UnboundedActualCharacteristicCapCurve
