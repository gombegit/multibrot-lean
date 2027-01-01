/- Resolve the otherwise unordered two-side hybrid correspondence
using a third genuine marked ray landing at a DIFFERENT point of
the little filled set. Actual full circular order supplies the
matching oriented side; no implicit orientation or LC theorem. -/
module
public import GeneralMultibrot.ActualHybridSectorCorrespondence
public import GeneralMultibrot.ActualHybridSideNoncollapseConverse
public import GeneralMultibrot.ActualFixedSectorComplements

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualHybridSectorCorrespondence GeneralMultibrot.ActualHybridSideNoncollapseConverse
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualAKLSOrientedHybridSides
set_option maxHeartbeats 2600000

/-- A third true landed ray at a different filled point belongs at
its landing to the correct open side, not merely its closure. -/
theorem actual_third_landing_inside_oriented_gap {d:ℕ}(hd:2≤d){c b z:ℂ}
    (hc:c∈multibrotSet d)(hz:z∈filledJuliaSet d c)(hne:z≠b)
    {A B C:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 b))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 b))
    (hC:Tendsto (fun t=>physicalStrip hd c (t,C)) (𝓝[>]0) (𝓝 z)):
    (C∈Ioo A B→z∈gapSector hd c b A B)∧
    (C∈Ioo B (A+1)→z∈gapSector hd c b B (A+1)):=by
  let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
  let U:=gapSector hd c b A B
  let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  have hLine:=actual_closed_pair_line hd hc hA hB
  obtain ⟨hUo,hWo,hUW,hCov,hRayU,hRayW⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hA hB
  have hzG:z∈Gᶜ:=by
    intro he
    have h:z∈filledJuliaSet d c∩G:=⟨hz,he⟩
    rw [hLine.2] at h
    exact hne h
  have hzCov:z∈U∪W:=hCov.symm ▸ hzG
  have hPos:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  constructor
  · intro hCU
    have hCl:z∈closure U:=mem_closure_of_tendsto hC (hPos.mono (fun t ht=>hRayU ⟨(t,C),⟨ht,hCU⟩,rfl⟩))
    have hWcl:closure U⊆Wᶜ:=closure_minimal (fun v hv hw=>disjoint_left.1 hUW hv hw) hWo.isClosed_compl
    exact hzCov.resolve_right (hWcl hCl)
  · intro hCW
    have hCl:z∈closure W:=mem_closure_of_tendsto hC (hPos.mono (fun t ht=>hRayW ⟨(t,C),⟨ht,hCW⟩,rfl⟩))
    have hUcl:closure W⊆Uᶜ:=closure_minimal (fun v hv hw=>disjoint_left.1 hUW hw hv) hUo.isClosed_compl
    have hzW:=hzCov.resolve_left (hUcl hCl)
    exact (opposite_sector_eq hd c b A B) ▸ hzW


end GeneralMultibrot.ActualAKLSOrientedHybridSides
