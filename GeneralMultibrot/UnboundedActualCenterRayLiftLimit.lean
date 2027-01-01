/- Continuous actual lifted exterior endpoints from uniform
superattracting center landing, including moving physical internal
and external angles and their exact selected deck class. -/
module
public import GeneralMultibrot.UnboundedActualCenterSideApprox
public import GeneralMultibrot.UnboundedActualFrameNearArm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.CenterDynamicalLC
open GeneralMultibrot.UnboundedActualCenterSideApprox GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedPLYLoopMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPunctureCharts GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualBasedOneRay
namespace GeneralMultibrot.UnboundedActualCenterRayLiftLimit
set_option maxHeartbeats 2000000

/-- The actual physical rays extend jointly continuously to the
closed logarithmic half-plane at every genuine center. -/
theorem actual_closed_exterior_log {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p):
    ∃ F:ℝ→ℂ,Continuous F ∧ range F=frontier (filledJuliaSet d c) ∧
      (∀ θ,θ∈landingAngles d hd c (F θ)) ∧
      ∃ V:ℂ→ℂ,ContinuousOn V H∧MapsTo V H (centerMarks d c)ᶜ∧
        (∀ z∈H,z.re=0→V z=F (z.im/(2*π)))∧
        ∀ z∈H,0<z.re→V z=physicalStrip hd c (z.re,z.im/(2*π)):=by
  obtain ⟨_,J,hJ,hRan,hNear⟩:=center_dynamical_local_connectivity hd hc
  let A:ℝ→sphere (0:ℂ) 1:=fun θ=>⟨phaseAngle θ,mem_sphere_zero_iff_norm.2 (norm_phaseAngle θ)⟩
  have hAc:Continuous A:=(show Continuous (phaseAngle:ℝ→ℂ) by unfold phaseAngle;fun_prop).subtype_mk _
  have hAs:Surjective A:=by
    intro u
    obtain ⟨θ,hθ⟩:=GeneralMultibrot.ActualCoLandingPeriod.exists_real_angle (mem_sphere_zero_iff_norm.1 u.2)
    exact ⟨θ,Subtype.ext hθ⟩
  let F:=J∘A
  have hF:Continuous F:=hJ.comp hAc
  have hFRange:range F=frontier (filledJuliaSet d c):=by unfold F;rw [range_comp,hAs.range_eq,image_univ,hRan]
  have hLand:∀ θ,θ∈landingAngles d hd c (F θ):=by
    intro θ
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) (𝓝[>]0) (𝓝 (J (A θ)))
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hN⟩:=hNear ε hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact hN (A θ) t ht
  let V:ℂ→ℂ:=fun z=>if 0<z.re then physicalStrip hd c (z.re,z.im/(2*π)) else F (z.im/(2*π))
  have hFangle:Continuous (fun z:ℂ=>F (z.im/(2*π))):=hF.comp (by fun_prop)
  have hClose:∀ε>0,∃δ>0,∀z∈H,z.re<δ→dist (V z) (F (z.im/(2*π)))<ε:=by
    intro ε hε
    obtain ⟨δ,hδ,hN⟩:=hNear ε hε
    refine ⟨δ,hδ,?_⟩
    intro z hz hzD
    by_cases he:0<z.re
    · dsimp [V]
      rw [if_pos he,physicalStrip_eq_angle_ray]
      exact hN (A (z.im/(2*π))) z.re ⟨he,hzD⟩
    · simp [V,he,hε]
  have hVc:ContinuousOn V H:=by
    intro z hz
    by_cases hPos:0<z.re
    · have hC:ContinuousOn (fun w:ℂ=>physicalStrip hd c (w.re,w.im/(2*π))) {w|0<w.re}:=
        (continuousOn_physicalStrip hd hc.mem_multibrotSet).comp (by fun_prop) (fun w hw=>hw)
      have hp:(ContinuousAt (fun w:ℂ=>physicalStrip hd c (w.re,w.im/(2*π))) z):=
        hC.continuousAt ((isOpen_lt continuous_const continuous_re).mem_nhds hPos)
      apply (hp.congr (by
        filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hPos] with w hw
        simp [V,hw])).continuousWithinAt
    · have hZero:z.re=0:=le_antisymm (le_of_not_gt hPos) hz
      rw [ContinuousWithinAt,Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ,hδ,hD⟩:=hClose (ε/2) (by linarith)
      have hzV:V z=F (z.im/(2*π)):=by simp [V,hPos]
      have h1:∀ᶠ w in 𝓝[H] z,w.re<δ:=
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_re continuous_const).mem_nhds (by change z.re<δ;rwa [hZero]))
      have h2:∀ᶠ w in 𝓝[H] z,dist (F (w.im/(2*π))) (F (z.im/(2*π)))<ε/2:=
        (Metric.tendsto_nhds.mp (hFangle.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)) _ (by linarith)
      filter_upwards [h1,h2,self_mem_nhdsWithin] with w hw h2 hH
      rw [hzV]
      exact (dist_triangle _ (F (w.im/(2*π))) _).trans_lt (by linarith [hD w hH hw])
  have hM:MapsTo V H (centerMarks d c)ᶜ:=by
    intro z hz he
    obtain ⟨i,hi⟩:=he
    have hInt:V z∈interior (filledJuliaSet d c):=hi ▸ (center_finite_interiority hd hc).2.1 i
    by_cases h:0<z.re
    · have hGreen:=greenPotential_zero_of_mem_filled hd (interior_subset hInt)
      dsimp [V] at hGreen
      rw [if_pos h,physicalStrip_green hd hc.mem_multibrotSet h] at hGreen
      linarith
    · have hJ:V z∈frontier (filledJuliaSet d c):=by dsimp [V];rw [if_neg h,←hFRange];exact mem_range_self _
      rw [frontier] at hJ
      exact hJ.2 hInt
  exact ⟨F,hF,hFRange,hLand,V,hVc,hM,fun z _ h=>by simp [V,h],fun z _ h=>if_pos h⟩

def exteriorInput (t θ:ℝ):ℂ:=(t:ℂ)+(2*π*θ:ℝ)*I
lemma exteriorInput_re(t θ:ℝ):(exteriorInput t θ).re=t:=by simp [exteriorInput]
lemma exteriorInput_im(t θ:ℝ):(exteriorInput t θ).im=2*π*θ:=by simp [exteriorInput]
lemma exteriorInput_H {t:ℝ} (ht:0≤t) (θ:ℝ):exteriorInput t θ∈H:=by
  change 0≤(exteriorInput t θ).re
  rwa [exteriorInput_re]

/-- One genuine continuous exterior lift, anchored at a prescribed
internal access, supplies all sufficiently close landed ray lifts
with their correct physical deck class. -/
theorem actual_lifted_end_limit {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀z∈H,‖A z‖<1)
    (hAe:∀z∈H,Q (A z)=G.H j (exp (-z)))
    {α θ:ℝ} {αs θs:ℕ→ℝ} (hα:Tendsto αs atTop (𝓝 α)) (hθ:Tendsto θs atTop (𝓝 θ))
    (hLand:θ∈landingAngles d hd c (G.H j (phaseAngle α)))
    (hLands:∀ n,θs n∈landingAngles d hd c (G.H j (phaseAngle (αs n))))
    {L:ℝ→ℂ} (hL:End d hd c Q A α θ L)
    (Ls:ℕ→ℝ→ℂ) (hLs:∀n,End d hd c Q A (αs n) (θs n) (Ls n)):
    ∀ s:ℝ,Tendsto (fun n=>Ls n s) atTop (𝓝 (L s)):=by
  obtain ⟨F,hF,_,hLand',V,hVc,hVm,hV0,hVp⟩:=actual_closed_exterior_log hd hc
  have hF0:∀ β γ:ℝ,γ∈landingAngles d hd c (G.H j (phaseAngle β))→V (exteriorInput 0 γ)=G.H j (phaseAngle β):=by
    intro β γ h
    rw [hV0 _ (exteriorInput_H le_rfl _) (exteriorInput_re _ _),exteriorInput_im]
    have hπ:2*π≠0:=by positivity
    rw [mul_comm (2*π) γ,mul_div_cancel_right₀ _ hπ]
    exact (center_landing_unique hLand').1 h
  have hQbase:Q (A (angleLog α))=V (exteriorInput 0 θ):=by
    rw [hAe _ (angleLog_H α),exp_angleLog,hF0 _ _ hLand]
  obtain ⟨B,hBc,hBm,hBe,hB0⟩:=lift_continuous_convex hQ (centerMarks_finite hc).isClosed.isOpen_compl
    Hconvex hVc hVm (exteriorInput_H le_rfl θ) (hAm _ (angleLog_H α)) hQbase
  have hAngleT:Tendsto (fun n=>angleLog (αs n)) atTop (𝓝[H] (angleLog α)):=by
    refine tendsto_nhdsWithin_iff.2 ⟨((show Continuous angleLog by unfold angleLog;fun_prop).tendsto _).comp hα,
      Eventually.of_forall (fun n=>angleLog_H _)⟩
  have hAα:Tendsto (fun n=>A (angleLog (αs n))) atTop (𝓝 (A (angleLog α))) :=
    (hAc _ (angleLog_H α)).tendsto.comp hAngleT
  have hInputT (t:ℝ) (ht:0≤t):Tendsto (fun n=>exteriorInput t (θs n)) atTop (𝓝[H] (exteriorInput t θ)):=by
    refine tendsto_nhdsWithin_iff.2 ⟨((show Continuous (exteriorInput t) by unfold exteriorInput;fun_prop).tendsto _).comp hθ,
      Eventually.of_forall (fun n=>exteriorInput_H ht _)⟩
  have hBθ:Tendsto (fun n=>B (exteriorInput 0 (θs n))) atTop (𝓝 (A (angleLog α))):=by
    rw [←hB0]
    exact (hBc _ (exteriorInput_H le_rfl θ)).tendsto.comp (hInputT 0 le_rfl)
  obtain ⟨W,hWo,hW,hWi⟩:=hQ.inj_near (hAm _ (angleLog_H α))
  have hEv:∀ᶠ n in atTop,B (exteriorInput 0 (θs n))=A (angleLog (αs n)):=by
    filter_upwards [hBθ.eventually (hWo.mem_nhds hW),hAα.eventually (hWo.mem_nhds hW)] with n hn hn'
    apply hWi hn hn'
    rw [hBe _ (exteriorInput_H le_rfl _),hF0 _ _ (hLands n),hAe _ (angleLog_H _),exp_angleLog]
  let D:ℝ→ℝ→ℂ:=fun γ s=>B (exteriorInput ((d:ℝ)^(-s)) γ)
  have hDH:∀ s γ:ℝ,exteriorInput ((d:ℝ)^(-s)) γ∈H:=fun s γ=>exteriorInput_H (by positivity) γ
  have hDE:∀γ s:ℝ,Q (D γ s)=dynamicalDepthPoint d hd c γ s:=by
    intro γ s
    have ht:0<(d:ℝ)^(-s):=by positivity
    dsimp [D]
    rw [hBe _ (hDH s γ),hVp _ (hDH s γ) (by rw [exteriorInput_re];exact ht),exteriorInput_re,exteriorInput_im]
    have hp:2*π≠0:=by positivity
    rw [mul_comm (2*π) γ,mul_div_cancel_right₀ _ hp]
    rfl
  have hDc:∀γ,Continuous (D γ):=fun γ=>continuousOn_univ.mp (hBc.comp (by unfold exteriorInput;fun_prop) (fun s _=>hDH s γ))
  have hDb:∀γ,Tendsto (D γ) atTop (𝓝 (B (exteriorInput 0 γ))):=by
    intro γ
    have ht:Tendsto (fun s:ℝ=>exteriorInput ((d:ℝ)^(-s)) γ) atTop (𝓝[H] (exteriorInput 0 γ)):=by
      refine tendsto_nhdsWithin_iff.2 ⟨((show Continuous (fun t:ℝ=>exteriorInput t γ) by unfold exteriorInput;fun_prop).tendsto _).comp (depth_height_tendsto hd),
        Eventually.of_forall (fun s=>hDH s γ)⟩
    exact (hBc _ (exteriorInput_H le_rfl _)).tendsto.comp ht
  have hDL:End d hd c Q A α θ (D θ):=⟨hDc θ,by simpa [hB0] using hDb θ,fun s=>⟨mem_ball_zero_iff.2 (hBm _ (hDH s θ)),hDE θ s⟩⟩
  have hLE:L=D θ:=actual_end_unique hd hQ hAm hL hDL
  intro s
  have hT:Tendsto (fun n=>D (θs n) s) atTop (𝓝 (D θ s)):=(hBc _ (hDH s θ)).tendsto.comp
    (hInputT _ (by positivity))
  rw [hLE]
  refine hT.congr' ?_
  filter_upwards [hEv] with n hn
  have he:End d hd c Q A (αs n) (θs n) (D (θs n)):=
    ⟨hDc _,by simpa [hn] using hDb (θs n),fun s=>⟨mem_ball_zero_iff.2 (hBm _ (hDH s _)),hDE _ s⟩⟩
  rw [actual_end_unique hd hQ hAm (hLs n) he]

end GeneralMultibrot.UnboundedActualCenterRayLiftLimit
