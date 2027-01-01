/- Reconstructed from the checked genuine sector approach and
actual ray-pair closure. All new source requires fresh checking. -/
module
public import GeneralMultibrot.ActualB13AuxiliaryAccessAlongPath
public import GeneralMultibrot.ActualSectorJordanApproach
public import GeneralMultibrot.ActualFixedSectorComplements
public import GeneralMultibrot.ActualCharacteristicPath
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualCharacteristicPath GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

/-- The local excluded side includes BOTH boundary rays near x
without admitting x itself. Arbitrary preconnected approaches
are handled by a preconnected set between P and closure P. -/
theorem actual_closed_sector_local_bridge {d:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈multibrotSet d){A B:ℝ}
    (hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c x)
    {K:Set ℂ}(hK:K⊆filledJuliaSet d c)(hx:x∈K)
    (hNo:Disjoint K (inside hd c x A B)){r:ℝ}(hr:0 < r):
    ∃δ>0,∃C:Set ℂ,IsPreconnected C∧
      C⊆(closure (inside hd c x A B)∩ball x r)\K∧
      (closure (inside hd c x A B)∩ball x δ)\K⊆C:=by
  let U:=inside hd c x A B
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hB
  obtain ⟨δ,hδ,P,hP,hPc,hTrace⟩:=actual_sector_local_approach hd hc hAB hB1 hAL hBL (half_pos hr)
  let C:=closure P\K
  have hPK:P⊆Kᶜ:=fun z hz hKz=>disjoint_left.1 hNo hKz (hP hz).1
  have hPC:P⊆C:=fun z hz=>⟨subset_closure hz,hPK hz⟩
  have hCP:C⊆closure P:=sdiff_subset
  have hCl:closure P⊆closure U∩closedBall x (r/2):=closure_minimal
    (fun z hz=>⟨subset_closure (hP hz).1,ball_subset_closedBall (hP hz).2⟩)
    (isClosed_closure.inter isClosed_closedBall)
  refine ⟨δ,hδ,C,hPc.subset_closure hPC hCP,?_,?_⟩
  · intro z hz
    exact ⟨⟨(hCl hz.1).1,mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 (hCl hz.1).2) (half_lt_self hr))⟩,hz.2⟩
  · intro z hz
    refine ⟨closure_mono hTrace ?_,hz.2⟩
    rw[mem_closure_iff_nhds]
    intro V hV
    obtain ⟨w,hwV,hwU⟩:=mem_closure_iff_nhds.1 hz.1.1 _ (inter_mem hV (isOpen_ball.mem_nhds hz.1.2))
    exact ⟨w,hwV.1,hwU,hwV.2⟩

/-- Clip the true closed sector to a bounded local approach; its
included boundary rays remain in exactly the same connected approach. -/
theorem actual_clipped_closed_sector_approach {d:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈multibrotSet d){A B:ℝ}(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c x)
    {K:Set ℂ}(hK:K⊆filledJuliaSet d c)(hx:x∈K)
    (hNo:Disjoint K (inside hd c x A B)){r:ℝ}(hr:0 < r):
    TauCeti.IsPreconnectedApproachAt ((closure (inside hd c x A B)∩ball x r)\K) x:=by
  apply TauCeti.isPreconnectedApproachAt_of_forall_exists_isPreconnected_superset
  intro ε hε
  obtain ⟨δ,hδ,C,hCc,hC,hTrace⟩:=actual_closed_sector_local_bridge hd hc hAB hB1 hA hB hK hx hNo (lt_min hr hε)
  refine ⟨δ,hδ,C,?_,hCc,?_⟩
  · intro z hz
    have H:=hC hz
    exact ⟨⟨⟨H.1.1,ball_subset_ball (min_le_left _ _) H.1.2⟩,H.2⟩,ball_subset_ball (min_le_right _ _) H.1.2⟩
  · intro z hz
    exact hTrace ⟨⟨hz.1.1.1,hz.2⟩,hz.1.2⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
