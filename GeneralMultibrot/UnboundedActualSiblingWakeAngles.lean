/- True landed parameter phases of a distinct boundary point of the
old hyperbolic component have lifts in its genuine characteristic wake.
This uses the actual ray cut topology, not a combinatorial tuning word. -/
module
public import GeneralMultibrot.ActualWakeHyperbolicSupport
public import GeneralMultibrot.ActualParameterRaySectors
public import GeneralMultibrot.ActualCharacteristicParameterWake
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSiblingWakeAngles
open ActualDynamicalRayOrder ActualCoLandingPeriod ActualShortestPortraitSector
open ActualCharacteristicParameterWake ActualWakeHyperbolicSupport ActualRepellingColandingLocus
open ParameterRaysCore ActualParameterShiftedModel ActualParameterSectorSeparation ActualParameterRaySectors
open PrimitiveHullInversion ActualDynamicalSectorSeparation
set_option maxHeartbeats 1600000

theorem actual_boundary_parameter_angle_in_wake {d n:ℕ}(hd:2≤d)(E:ExteriorData d)
    {c r₀ r:ℂ}(hc:c∈hyperbolicLocus d)(hr₀:r₀∈parabolicReturnParameters d n)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) c)) (hrne:r≠r₀)
    {α β:ℝ}(hAB:α<β)(hB1:β<α+1)
    (hA:Tendsto (rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 r₀))
    (hB:Tendsto (rayPt E (phaseAngle β)) (𝓝[>]0) (𝓝 r₀))
    (hcW:c∈connectedComponentIn (actualClosedParameterRay E α r₀∪actualClosedParameterRay E β r₀)ᶜ (parameterStrip E (1,(α+β)/2)))
    {θ:ℝ}(hL:Tendsto (rayPt E (phaseAngle θ)) (𝓝[>]0) (𝓝 r)):
    ∃ a∈Ioo α β,phaseAngle a=phaseAngle θ:=by
  let G:=actualClosedParameterRay E α r₀∪actualClosedParameterRay E β r₀
  let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(α+β)/2))
  let V:=connectedComponentIn Gᶜ (parameterStrip E (1,(β+α+1)/2))
  have hAS:Tendsto (fun t=>parameterStrip E (t,α)) (𝓝[>]0) (𝓝 r₀):=
    parameterStrip_lands hd E (by rw [strip_zero_phaseAngle];exact hA)
  have hBS:Tendsto (fun t=>parameterStrip E (t,β)) (𝓝[>]0) (𝓝 r₀):=
    parameterStrip_lands hd E (by rw [strip_zero_phaseAngle];exact hB)
  have hLine:=actual_parameter_closed_pair_line hd E hAS hBS
  have hrM:=hyperbolicComponent_closure_subset_multibrot hd c hr
  have hHG:=actual_hyperbolic_component_inside_wake hd E hc hr₀ hA hB hcW
  have hrUcl:r∈closure U:=closure_mono (hHG.trans sdiff_subset) hr
  have hrU:r∈U:=by
    apply (CutTopology.closure_comp hLine.1 _ hrUcl).resolve_right
    intro he
    have hh:r∈({r₀}:Set ℂ):=by rw [←hLine.2];exact ⟨hrM,he⟩
    exact hrne hh
  obtain ⟨hUo,hVo,hDis,_,hEU,hEV⟩:=parameter_ray_pair_two_components hd E hAB hB1 hAS hBS
  obtain ⟨j,hj0,hj1⟩:=normalize_angle_interval α θ
  let a:ℝ:=θ+j
  have haθ:phaseAngle a=phaseAngle θ:=phaseAngle_add_int θ j
  have haS:Tendsto (fun t=>parameterStrip E (t,a)) (𝓝[>]0) (𝓝 r):=
    parameterStrip_lands hd E (by rw [strip_zero_phaseAngle,haθ];exact hL)
  obtain ⟨s,hsU,hs⟩:=((haS.eventually (hUo.mem_nhds hrU)).and self_mem_nhdsWithin).exists
  have hs0:0<s:=hs
  have hLcut:parameterStrip E (s,a)∉G:=connectedComponentIn_subset _ _ hsU
  have haneα:a≠α:=by
    intro he
    apply hLcut;left
    exact ⟨s,hs0.le,by rw [completedParameterRay,extendLanding,if_pos hs0,he]⟩
  have haneβ:a≠β:=by
    intro he
    apply hLcut;right
    exact ⟨s,hs0.le,by rw [completedParameterRay,extendLanding,if_pos hs0,he]⟩
  have haβ:a<β:=by
    by_contra! hh
    have hlt:β<a:=lt_of_le_of_ne hh (Ne.symm haneβ)
    exact Set.disjoint_left.1 hDis hsU (hEV ⟨(s,a),⟨hs0,⟨hlt,hj1⟩⟩,rfl⟩)
  exact ⟨a,⟨lt_of_le_of_ne hj0 (Ne.symm haneα),haβ⟩,haθ⟩

end GeneralMultibrot.UnboundedActualSiblingWakeAngles
