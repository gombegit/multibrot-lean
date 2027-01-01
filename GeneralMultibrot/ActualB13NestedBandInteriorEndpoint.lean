/- The complete physical A-to-B band closes by at most one genuine
deck turn of the actual small-hole ring. This supplies the last
rank cap without confusing arbitrary ambient universal deck
transformations and the peripheral generator. Reconstructed draft. -/
module
public import GeneralMultibrot.ActualB13ContinuedLiftLimit
public import GeneralMultibrot.ActualPhysicalNestedRingBasedLine
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3600000

theorem actual_nested_band_interior_endpoint {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d){W K Q:Set ℂ}(hW:IsOpen W)(hK:IsCompact K)
    (ha:a∈W\K)(A:RingCoordinates W Q)(B:RingCoordinates W K)
    {α β θ:ℝ}(hθ:θ∈Icc α β)(hl:θ∈landingAngles d hd c a)
    {V:ℝ×ℝ→ℂ}(hVc:ContinuousOn V (Icc α β×ˢIoo 0 1))
    (hVm:MapsTo V (Icc α β×ˢIoo 0 1) (S A.h))
    (hVP:∀z∈Icc α β×ˢIoo 0 1,A.P (V z)=physicalStrip hd c (z.2,z.1))
    {U:ℂ→ℂ}(hUd:DifferentiableOn ℂ U (S A.h))(hUm:MapsTo U (S A.h) (S B.h))
    (hUP:∀z∈S A.h,B.P (U z)=A.P z):
    ∃b∈S B.h,B.P b=a∧Tendsto (fun t:ℝ=>U (V (θ,t))) (𝓝[>]0) (𝓝 b):=by
  let S₀:=Icc α β×ˢIoo (0:ℝ) 1
  let L:=fun z:ℝ×ℝ=>U (V z)
  have hLc:ContinuousOn L S₀:=hUd.continuousOn.comp hVc hVm
  have hLm:MapsTo L S₀ (S B.h):=hUm.comp hVm
  have hLP:∀z∈S₀,B.P (L z)=physicalStrip hd c (z.2,z.1):=fun z hz=>
    (hUP _ (hVm hz)).trans (hVP _ hz)
  let κ:=completedRay hd c θ a
  have hκL:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 a):=by
    simp only[physicalStrip_eq_angle_ray];exact hl
  have hκc:Continuous κ:=completedRay_continuous hd hc hκL
  have hκm:MapsTo κ (Ico 0 1) (W\K):=by
    intro t ht
    rcases ht.1.eq_or_lt with he|he
    · rw[←he]
      simpa[κ,completedRay,extendLanding] using (show a∈W\K from ha)
    · have h':t∈Ioo (0:ℝ) 1:=⟨he,ht.2⟩
      rw[show κ t=physicalStrip hd c (t,θ) from by simp[κ,completedRay,extendLanding,he],
        ←hLP (θ,t) ⟨hθ,h'⟩]
      exact B.chart.af.maps (hLm ⟨hθ,h'⟩)
  let g:=fun t:ℝ=>cs B.h (L (θ,t))
  have hT:MapsTo (fun t:ℝ=>(θ,t)) (Ioo 0 1) S₀:=fun t ht=>⟨hθ,ht⟩
  have hgc:ContinuousOn g (Ioo 0 1):=(cs_diff B.chart.af.h_pos).continuousOn.comp
    (hLc.comp (continuous_const.prodMk continuous_id).continuousOn hT) (hLm.comp hT)
  have hgm:MapsTo g (Ioo 0 1) (ball 0 1):=fun t ht=>cs_mem B.chart.af.h_pos (hLm (hT ht))
  have hEq : ∀ t:ℝ, t∈Ioo 0 1 → (B.P ∘ ds B.h) (g t)=κ t := by
    intro t ht
    change B.P (ds B.h (cs B.h (L (θ,t))))=κ t
    rw[ds_cs B.chart.af.h_pos (hLm (hT ht)),hLP _ (hT ht)]
    simp[κ,completedRay,extendLanding,ht.1]
  obtain ⟨v,hv,hvP,hvL⟩:=actual_continued_disk_lift_limit
    (actual_end_disk_cover B.chart.af) (hW.sdiff hK.isClosed) one_pos hκc.continuousOn hκm hgc hgm hEq
  refine ⟨ds B.h v,ds_mem B.chart.af.h_pos hv,?_,?_⟩
  · simpa[κ,completedRay,extendLanding] using hvP
  · refine (((ds_diff B.h).differentiableAt (isOpen_ball.mem_nhds hv)).continuousAt.tendsto.comp hvL).congr' ?_
    filter_upwards[Ioo_mem_nhdsGT one_pos] with t ht
    exact ds_cs B.chart.af.h_pos (hLm (hT ht))

end GeneralMultibrot.ActualNormalizedFilledEnd
