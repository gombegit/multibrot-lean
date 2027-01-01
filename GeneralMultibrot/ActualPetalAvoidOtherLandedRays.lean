/- A true compact petal in the filled Julia set cannot meet the
positive-height part of a genuine ray. Attachment to another
child is excluded by the actual compact petal/child disjointness. -/
module
public import GeneralMultibrot.ActualLandedRaySectorReservoir
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.DynamicalRays GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_landed_ray_only_anchor_in_filled {d:ℕ}(hd:2≤d){c v:ℂ}(hc:c∈multibrotSet d)
    {α:ℝ}(hα:α∈landingAngles d hd c v)
    {z:ℂ}(hZ:z∈actualClosedRay hd c α v)(hK:z∈filledJuliaSet d c):z=v:=by
  have hLand:Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>] 0) (𝓝 v):=by
    simpa only[physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hα
  obtain ⟨t,ht,rfl⟩:=hZ
  have hG:=greenPotential_zero_of_mem_filled hd hK
  rw[completedRay_green hd hc hLand _ ht] at hG
  have ht0:t=0:=hG
  simp[ht0,completedRay,extendLanding]

theorem actual_petal_disjoint_other_landed_ray {d:ℕ}(hd:2≤d){c v:ℂ}(hc:c∈multibrotSet d)
    {α:ℝ}(hα:α∈landingAngles d hd c v){Q T:Set ℂ}
    (hQ:Q⊆filledJuliaSet d c)(hDis:Disjoint Q T)(hv:v∈T):
    Disjoint Q (T∪actualClosedRay hd c α v):=by
  refine disjoint_left.2 ?_
  intro z hz hZT
  rcases hZT with h|h
  · exact disjoint_left.1 hDis hz h
  · have he:=actual_landed_ray_only_anchor_in_filled hd hc hα h (hQ hz)
    exact disjoint_left.1 hDis (he ▸ hz) hv

end GeneralMultibrot.ActualNormalizedFilledEnd
