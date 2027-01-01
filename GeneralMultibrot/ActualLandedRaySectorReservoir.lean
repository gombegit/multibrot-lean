/- Every other genuine child is joined to the outside of the old
host by ONE true landed ray at its own anchor. This realizes the
whole removed obstacle and the selected simply connected petal
reservoir without a hypothetical connected boundary. -/
module
public import GeneralMultibrot.ActualPetalSectorReservoir
public import GeneralMultibrot.ActualSectorSimplyConnected
public import GeneralMultibrot.ActualOrbitPortraitUnlink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualSectorSimplyConnected
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

theorem actual_landed_ray_sector_reservoir {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {ι:Type*}[Finite ι]{Ω Q S₀:Set ℂ}
    (hΩ:IsOpen Ω)(hΩb:IsBounded Ω)(hΩf:IsPreconnected Ωᶜ)
    (T:ι→Set ℂ)(hTc:∀i,IsCompact (T i))(hTp:∀i,IsPreconnected (T i))
    (v:ι→ℂ)(hv:∀i,v i∈T i)(α:ι→ℝ)(hα:∀i,α i∈landingAngles d hd c (v i))
    {a:ℂ}(ha:a∈Q)(hQc:IsPreconnected Q)
    (hQ:Q⊆Ω\⋃i,(T i∪actualClosedRay hd c (α i) (v i)))
    (hS:IsPreconnected S₀)(hS₀:S₀⊆Ω\⋃i,(T i∪actualClosedRay hd c (α i) (v i)))
    (hA:a∈closure S₀):
    ∃W:Set ℂ,IsOpen W∧IsSimplyConnected W∧IsBounded W∧Q⊆W∧S₀⊆W∧
      W⊆Ω\⋃i,(T i∪actualClosedRay hd c (α i) (v i)):=by
  let R:=fun i=>T i∪actualClosedRay hd c (α i) (v i)
  have hLand:∀i,Tendsto (fun t=>physicalStrip hd c (t,α i)) (𝓝[>] 0) (𝓝 (v i)):=by
    intro i
    simpa only[physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hα i
  have hRc:∀i,IsClosed (R i):=by
    intro i
    have H: IsClosed (actualClosedRay hd c (α i) (v i)):=by
      simpa only[union_self] using (actual_closed_pair_line hd hc (hLand i) (hLand i)).1
    exact (hTc i).isClosed.union H
  have hRp:∀i,IsPreconnected (R i):=by
    intro i
    have H:v i∈actualClosedRay hd c (α i) (v i):=⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
    exact (hTp i).union _ (hv i) H (completedRay_preconnected hd hc (hα i))
  have hMeet:∀i,(R i∩Ωᶜ).Nonempty:=by
    intro i
    by_contra h
    have hSub:actualClosedRay hd c (α i) (v i)⊆Ω:=by
      intro z hz
      by_contra hzΩ
      exact h ⟨z,Or.inr hz,hzΩ⟩
    exact actual_completed_ray_unbounded hd hc (hLand i) (hΩb.subset hSub)
  exact actual_petal_sector_reservoir hΩ hΩb hΩf R hRc hRp hMeet ha hQc hQ hS hS₀ hA

end GeneralMultibrot.ActualNormalizedFilledEnd
