/-
Private general-degree Multibrot. Actual normalized parent characteristic
sector in any genuine shifted phase. Unordered phase correspondence is
sufficient; the material critical-value witness selects the true side.
-/
module
public import GeneralMultibrot.ActualRelativeChildChartImages
public import GeneralMultibrot.ActualHybridSectorCorrespondence
public import GeneralMultibrot.ActualHybridAttachmentInjection

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualHybridSectorCorrespondence GeneralMultibrot.ActualHybridAttachmentInjection
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualHybridPositivePhaseChart GeneralMultibrot.ActualTubeSheetSelection
noncomputable section
namespace GeneralMultibrot.ActualRelativeSectorChart
set_option maxHeartbeats 1800000

theorem actual_shifted_phase_limit_of_power_eq {d k:ℕ} (hd:2≤d) {c a v:ℂ}
    (hc:c∈multibrotSet d) (J:ℂ→ℂ) {A B:ℝ}
    (hEq:(phaseAngle A)^(d^k)=phaseAngle B)
    (hLim:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun t=>globalPhi d hd a ((J∘((criticalIter d c)^[k])) (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 v) := by
  have hP:phaseAngle ((d:ℝ)^k*A)=phaseAngle B:=by
    rw [show (d:ℝ)^k=((d^k:ℕ):ℝ) by simp,phaseAngle_pow];exact hEq
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.mp hP
  apply (actual_shifted_phase_limit_iff (k:=k) hd hc J A).2
  simpa only [hj,physical_turn] using hLim

/-- Exact physical→intrinsic sector orientation by actual material.
A chosen point of the physical old little-fill side maps into the
specified intrinsic sector; therefore the whole side maps there,
independently of the order of the transferred endpoint pair. -/
theorem actual_selected_sector_correspondence {d:ℕ} (hd:2≤d)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    {A B P Q:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hPQ:P<Q) (hQ1:Q<P+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    {K V:Set ℂ} (hK:IsCompact K) (hb:b∈K) (hKG:K⊆filledJuliaSet d c)
    (hVo:IsOpen V) (hKV:K⊆V)
    {J:ℂ→ℂ} (hJc:ContinuousOn J V) (hJi:InjOn J V)
    (hJopen:∀ W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hImg:J '' K=filledJuliaSet d a)
    (hP:P∈landingAngles d hd a (J b)) (hQ:Q∈landingAngles d hd a (J b))
    (hEnds:
      (Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle P))∧
       Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle Q)))∨
      (Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle Q))∧
       Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle P))))
    (hPhysical:(K∩inside hd c b A B).Nonempty ∧ (K∩outside hd c b A B).Nonempty)
    {x:ℂ} (hx:x∈K∩inside hd c b A B) (hxImg:J x∈inside hd a (J b) P Q) :
    J '' (K∩inside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) P Q ∧
    J '' (K∩outside hd c b A B)=filledJuliaSet d a∩outside hd a (J b) P Q := by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hPL:Tendsto (fun t=>physicalStrip hd a (t,P)) (𝓝[>] 0) (𝓝 (J b)):=by
    simp only [physicalStrip_eq_angle_ray];exact hP
  have hQL:Tendsto (fun t=>physicalStrip hd a (t,Q)) (𝓝[>] 0) (𝓝 (J b)):=by
    simp only [physicalStrip_eq_angle_ray];exact hQ
  obtain ⟨_,_,hDis,_,_,_⟩:=dynamical_ray_pair_two_components hd ha hPQ hQ1 hPL hQL
  have hSide:
      (J '' (K∩inside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) P Q ∧
        J '' (K∩outside hd c b A B)=filledJuliaSet d a∩outside hd a (J b) P Q)∨
      (J '' (K∩inside hd c b A B)=filledJuliaSet d a∩outside hd a (J b) P Q ∧
        J '' (K∩outside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) P Q):=by
    rcases hEnds with ⟨hAP,hBQ⟩|⟨hAQ,hBP⟩
    · exact actual_hybrid_sector_correspondence hd hc ha hAB hB1 hPQ hQ1 hAL hBL hK hb hKG
        hVo hKV hJc hJi hJopen hImg hPL hQL hAP hBQ hPhysical
    · have hP1:P+1∈landingAngles d hd a (J b):=by simpa using landingAngles_add_int hP 1
      have hP1L:Tendsto (fun t=>physicalStrip hd a (t,P+1)) (𝓝[>] 0) (𝓝 (J b)):=by
        simp only [physicalStrip_eq_angle_ray];exact hP1
      have hTurn:phaseAngle (P+1)=phaseAngle P:=by simpa using phaseAngle_add_int P 1
      have hBP1:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle (P+1))):=by
        rwa [hTurn]
      have h:=actual_hybrid_sector_correspondence hd hc ha hAB hB1 hQ1 (show P+1<Q+1 by linarith)
        hAL hBL hK hb hKG hVo hKV hJc hJi hJopen hImg hQL hP1L hAQ hBP1 hPhysical
      change (J '' (K∩inside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) Q (P+1) ∧
        J '' (K∩outside hd c b A B)=filledJuliaSet d a∩outside hd a (J b) Q (P+1))∨
        (J '' (K∩inside hd c b A B)=filledJuliaSet d a∩outside hd a (J b) Q (P+1) ∧
        J '' (K∩outside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) Q (P+1)) at h
      rw [inside_swap,outside_swap] at h
      exact h.symm
  rcases hSide with h|h
  · exact h
  · have e:J x∈J '' (K∩inside hd c b A B):=mem_image_of_mem J hx
    rw [h.1] at e
    exact (disjoint_left.1 hDis hxImg e.2).elim

end GeneralMultibrot.ActualRelativeSectorChart
