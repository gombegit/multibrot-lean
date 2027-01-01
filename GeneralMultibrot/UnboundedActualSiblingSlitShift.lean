/- A shifted genuine parent-center ray of the slow portrait is in the
old characteristic slit only at its critical-value Fatou phase. The
endpoint cannot coincide with the old dividing point, because its
actual angular period is strictly larger. -/
module
public import GeneralMultibrot.UnboundedActualParentDigitWake
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSiblingSlitShift
open ActualDynamicalBoettcher DynamicalRays ActualDynamicalRayOrder ActualRayReturnOrder
open ActualCoLandingPeriod ActualShortestPortraitSector ActualRayStripPullback ActualOrbitPortraitUnlink
open ActualDynamicalRaySectors ActualDynamicalSectorSeparation CenterContactDynamics CenterContactClassification
open CenterPhaseDynamics CenterInternalFixedMarks CenterDynamicalLC UnboundedActualCenterWind FatouComponentCover
set_option maxHeartbeats 2300000

theorem actual_shift_in_parent_slit {d p q:ℕ}(hd:2≤d)(hp:2≤p)(hq:2≤q)
    {c:ℂ}(hc:IsCenter d c p)(G:MarkedPhaseFamily d p c)
    {α β:ℝ}(hAB:α<β)(hB1:β<α+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,β)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hAP:(phaseAngle α)^(d^p)=phaseAngle α)
    (hMark:G.H 1 1∈phaseContacts d c p 1)(hμ:cycleMultiplier d c (G.H 1 1) p≠0)
    (hOnly:∀ z∈centerMarks d c,z∈connectedComponentIn
      (actualClosedRay hd c α (G.H 1 1)∪actualClosedRay hd c β (G.H 1 1))ᶜ
      (physicalStrip hd c (1,(α+β)/2))→z=c)
    {γ θ:ℝ}{z:ℂ}(hγ:γ∈landingAngles d hd c z)(hz:z∈closure (phaseFatou d c 1))
    (hθ:θ∈Ioo α β)(hθP:(phaseAngle θ)^(d^(p*q))=phaseAngle θ)
    (hθMin:∀ i,0 < i →(phaseAngle θ)^(d^i)=phaseAngle θ→p*q ≤ i)
    {i:ℕ}(hShift:phaseAngle θ=(phaseAngle γ)^(d^i)):p∣i:=by
  let a:=G.H 1 1
  let K:=filledJuliaSet d c
  let L:=actualClosedRay hd c α a∪actualClosedRay hd c β a
  let U:=connectedComponentIn Lᶜ (physicalStrip hd c (1,(α+β)/2))
  let w:=orbitPoint d c z i
  have hp0:0<p:=by omega
  have hWLand:θ∈landingAngles d hd c w:=by
    have hh:=phase_lands_iterate hd hc.mem_multibrotSet hγ i
    change Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) c (phaseAngle ((d:ℝ)^i*γ))) (𝓝[>]0) (𝓝 w) at hh
    rw [show (d:ℝ)^i=((d^i:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,←hShift] at hh
    exact hh
  have hWcl:w∈closure (phaseFatou d c (1+i)):=by
    rw [←phase_iterate_closure_image hd hc 1 i]
    exact ⟨z,hz,rfl⟩
  have hLine:=actual_closed_pair_line hd hc.mem_multibrotSet hA hB
  have haP:orbitPoint d c a p=a:=by
    have hh:=actual_marked_phase_return hp0 G 1 (by omega) (1:ℂ) (by simp)
    simpa only [a,orbitPoint,one_pow] using hh
  have hWa:w≠a:=by
    intro he
    have hAL:α∈landingAngles d hd c a:=by simpa only [a,landingAngles,Set.mem_ofPred_eq,physicalStrip_eq_angle_ray] using hA
    have hWL:θ∈landingAngles d hd c a:=by rwa [he] at hWLand
    have hCopy:=periodic_phase_transfer_mul hd hc.mem_multibrotSet haP hμ
      (norm_phaseAngle α) (norm_phaseAngle θ) hAL hWL (r:=1) (s:=q) (by omega) (by simpa using hAP) hθP
    have hBad:=hθMin p hp0 (by simpa using hCopy)
    nlinarith
  have hWK:w∈K:=closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c) hWcl
  have hWL:w∉L:=by
    intro he
    have hh:w∈({a}:Set ℂ):=by rw [←hLine.2];exact ⟨hWK,he⟩
    exact hWa hh
  obtain ⟨hUo,_,_,_,hEU,_⟩:=dynamical_ray_pair_two_components hd hc.mem_multibrotSet hAB hB1 hA hB
  have hLθ:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 w):=by
    simpa only [physicalStrip_eq_angle_ray,landingAngles,Set.mem_ofPred_eq] using hWLand
  have hWUcl:w∈closure U:=by
    apply mem_closure_of_tendsto hLθ
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hEU ⟨(t,θ),⟨ht,hθ⟩,rfl⟩
  have hWU:w∈U:=(CutTopology.closure_comp hLine.1 _ hWUcl).resolve_right hWL
  let F:=phaseFatou d c (1+i)
  have hFsub:F⊆Lᶜ:=by
    intro v hv hvL
    have hvInt:v∈interior K:=connectedComponentIn_subset _ _ hv
    have hvK:v∈K:=interior_subset hvInt
    have he:v=a:=by
      have hh:v∈({a}:Set ℂ):=by rw [←hLine.2];exact ⟨hvK,hvL⟩
      exact hh
    have haJ:=actual_phase_contact_frontier hd hc hMark
    rw [he] at hvInt
    exact haJ.2 hvInt
  obtain ⟨v,hvU,hvF⟩:=mem_closure_iff.1 hWcl U hUo hWU
  have hFU:F⊆U:=by
    have hh: F⊆connectedComponentIn Lᶜ v:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hvF hFsub
    rwa [←connectedComponentIn_eq hvU] at hh
  have hcInt:(criticalIter d c)^[1+i] 0∈interior K:=(center_finite_interiority hd hc).2.1 (1+i)
  have hzF:orbitPoint d c 0 (1+i)∈F:=mem_connectedComponentIn hcInt
  have heq:orbitPoint d c 0 (1+i)=c:=hOnly _ ⟨1+i,rfl⟩ (hFU hzF)
  have hc1:orbitPoint d c 0 1=c:=by
    rw [orbitPoint,iterate_one]
    change (0:ℂ)^d+c=c
    rw [zero_pow (by omega:d≠0),zero_add]
  have hcp:ExactPeriodicPoint d c c p:=by simpa only [hc1] using exact_periodic_shift hc 1
  have hFix:orbitPoint d c c i=c:=by
    calc
      _=orbitPoint d c (orbitPoint d c 0 1) i:=congrArg (fun x=>orbitPoint d c x i) hc1.symm
      _=orbitPoint d c 0 (1+i):=by rw [←orbitPoint_add,add_comm i 1]
      _=c:=heq
  simpa only [hcp.2] using (show IsPeriodicPt (criticalIter d c) i c from hFix).minimalPeriod_dvd

end GeneralMultibrot.UnboundedActualSiblingSlitShift
