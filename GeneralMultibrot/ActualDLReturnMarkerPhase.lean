/- Exact physical ray limit in a selected local return collar.
Every marked inverse ray maps to the same true target ordinary
direction, using the actual full polynomial iterate on positive
heights. Absolute time and reduced local cover degree are kept
separate. -/
module
public import GeneralMultibrot.ActualDLPhysicalWindowBand
public import GeneralMultibrot.ActualDLInverseOrdinaryDegree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLPhysicalWindowOrder
open GeneralMultibrot.ActualDLPhysicalWindowBand GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualDLAttachmentSectorMarks
namespace GeneralMultibrot.ActualDLReturnMarkerPhase
set_option maxHeartbeats 1200000

/-- The completed actual ray lies in a genuine open collar of any
compact filled obstacle near its own physical landing. -/
theorem actual_completed_ray_near_collar {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {K U:Set ℂ}(hKG:K⊆filledJuliaSet d c)(hU:IsOpen U)(hKU:K⊆U)
    (R:RaySector hd c)(hx:R.x∈K):
    ∀ᶠ t in 𝓝[>] (0:ℝ),completedRay hd c R.A R.x t∈U\K:=by
  have hL:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Al
  have hC:=completedRay_continuous hd hc hL
  have hAt:completedRay hd c R.A R.x 0=R.x:=by simp[completedRay,extendLanding]
  have hNear:∀ᶠ t in 𝓝[>] (0:ℝ),completedRay hd c R.A R.x t∈U:=by
    have ht:=hC.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    rw[hAt] at ht
    exact ht.eventually (hU.mem_nhds (hKU hx))
  filter_upwards [hNear,(show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos)] with t ht ht'
  exact ⟨ht,physical_ray_outside_compact hc hKG hL t ⟨ht'.1,ht'.2.le⟩⟩

/-- Actual iterate of any physical inverse marked ray has the
prescribed true target phase limit. The exponent d^t is the
GLOBAL angle degree, not the reduced physical local degree
that appears in the real covering. -/
theorem actual_return_marker_target_limit {d t:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    (R P:RaySector hd c)(hA:(phaseAngle P.A)^(d^t)=phaseAngle R.A)
    {θ:ℂ→ℂ}{q:ℂ}
    (hL:Tendsto (θ∘completedRay hd c R.A R.x) (𝓝[>] 0) (𝓝 q)):
    Tendsto (θ∘((criticalIter d c)^[t])∘completedRay hd c P.A P.x) (𝓝[>] 0) (𝓝 q):=by
  let D:ℝ:=(d:ℝ)^t
  have hD:0<D:=by positivity
  have hAngle:phaseAngle (D*P.A)=phaseAngle R.A:=by
    have hh:=phaseAngle_pow P.A (d^t)
    push_cast at hh
    exact hh.trans hA
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hAngle
  have hMul:Tendsto (fun s:ℝ=>D*s) (𝓝[>]0) (𝓝[>]0):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hh:Continuous fun s:ℝ=>D*s:=continuous_const.mul continuous_id
      simpa only[mul_zero] using (hh.continuousAt (x:=0)).tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · exact (show ∀ᶠ s in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin).mono fun s hs=>mul_pos hD hs
  have hQ: Tendsto (fun s=>θ (physicalStrip hd c (D*s,R.A))) (𝓝[>] 0) (𝓝 q):=
    (physicalStrip_phase_of_completed hL).comp hMul
  refine hQ.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with s hs
  change 0<s at hs
  change θ (physicalStrip hd c (D*s,R.A))=θ (((criticalIter d c)^[t]) (completedRay hd c P.A P.x s))
  rw[completedRay,extendLanding,if_pos hs,physicalStrip_iterate hd hc (q:=(s,P.A)) hs t]
  congr 1
  change physicalStrip hd c (D*s,R.A)=physicalStrip hd c (D*s,D*P.A)
  exact (physicalStrip_fibers hd hc (q:=(D*s,R.A)) (q':=(D*s,D*P.A)) (mul_pos hD hs) (mul_pos hD hs)).2 ⟨rfl,j,hj⟩

end GeneralMultibrot.ActualDLReturnMarkerPhase
