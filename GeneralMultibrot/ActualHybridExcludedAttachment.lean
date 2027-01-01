/-
Private general-degree Multibrot.
Exact return injectivity on the excluded side of a true critical-child
boundary pair. The normalization does not assume a global extension
of hybrid conjugacy or cyclic orientation sign.
-/
module
public import GeneralMultibrot.ActualHybridSectorCorrespondence
public import GeneralMultibrot.ActualOldAttachmentTransport

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualHybridSectorCorrespondence
open GeneralMultibrot.ActualOldCriticalGate
noncomputable section
namespace GeneralMultibrot.ActualHybridExcludedAttachment
set_option maxHeartbeats 2000000

/-- Both possible marked phase orderings are allowed. The two material
side pieces match exactly, up to swap, through the true open chart. -/
theorem actual_unordered_hybrid_sector_correspondence {d:ℕ} (hd:2≤d)
    {c a b:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    {A B P Q:ℝ} (hAB:A<B) (hB1:B<A+1) (hPQ:P<Q) (hQ1:Q<P+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    {K V:Set ℂ} (hK:IsCompact K) (hb:b∈K) (hKG:K⊆filledJuliaSet d c)
    (hVo:IsOpen V) (hKV:K⊆V)
    {J:ℂ→ℂ} (hJc:ContinuousOn J V) (hJi:InjOn J V)
    (hJopen:∀ W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hImg:J '' K=filledJuliaSet d a)
    (hP:P∈landingAngles d hd a (J b)) (hQ:Q∈landingAngles d hd a (J b))
    (hLimits:
      (Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle P))∧
        Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle Q)))∨
      (Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle Q))∧
        Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle P))))
    (hPhysical:(K∩inside hd c b A B).Nonempty∧(K∩outside hd c b A B).Nonempty) :
    let U:=inside hd c b A B
    let E:=outside hd c b A B
    let M:=filledJuliaSet d a
    let S:=inside hd a (J b) P Q
    let T:=outside hd a (J b) P Q
    (J '' (K∩U)=M∩S ∧ J '' (K∩E)=M∩T)∨
      (J '' (K∩U)=M∩T ∧ J '' (K∩E)=M∩S) := by
  dsimp only
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hPL:Tendsto (fun t=>physicalStrip hd a (t,P)) (𝓝[>] 0) (𝓝 (J b)):=by simp only [physicalStrip_eq_angle_ray];exact hP
  have hQL:Tendsto (fun t=>physicalStrip hd a (t,Q)) (𝓝[>] 0) (𝓝 (J b)):=by simp only [physicalStrip_eq_angle_ray];exact hQ
  rcases hLimits with ⟨hA',hB'⟩|⟨hA',hB'⟩
  · exact actual_hybrid_sector_correspondence hd hc ha hAB hB1 hPQ hQ1 hAL hBL hK hb hKG hVo hKV hJc hJi hJopen hImg hPL hQL hA' hB' hPhysical
  · have hP1:P+1∈landingAngles d hd a (J b):=by simpa using landingAngles_add_int hP 1
    have hP1L:Tendsto (fun t=>physicalStrip hd a (t,P+1)) (𝓝[>] 0) (𝓝 (J b)):=by simp only [physicalStrip_eq_angle_ray];exact hP1
    have hPe:phaseAngle (P+1)=phaseAngle P:=by simpa using phaseAngle_add_int P 1
    have hB1':Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle (P+1))):=by rwa [hPe]
    have hCorr:=actual_hybrid_sector_correspondence hd hc ha hAB hB1 hQ1 (show P+1<Q+1 by linarith)
      hAL hBL hK hb hKG hVo hKV hJc hJi hJopen hImg hQL hP1L hA' hB1' hPhysical
    have hEqI:inside hd a (J b) Q (P+1)=outside hd a (J b) P Q:=by
      simp only [inside,outside,cut,closedRay_phase_eq,hPe]
      rw [union_comm,show (Q+(P+1))/2=(Q+P+1)/2 by ring]
    have hEqE:outside hd a (J b) Q (P+1)=inside hd a (J b) P Q:=by
      simp only [inside,outside,cut,closedRay_phase_eq,hPe]
      rw [union_comm,show (P+1+Q+1)/2=(P+Q)/2+(1:ℤ) by push_cast;ring,physical_turn]
    change (J '' (K∩inside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) Q (P+1) ∧
        J '' (K∩outside hd c b A B)=filledJuliaSet d a∩outside hd a (J b) Q (P+1))∨
      (J '' (K∩inside hd c b A B)=filledJuliaSet d a∩outside hd a (J b) Q (P+1) ∧
        J '' (K∩outside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) Q (P+1)) at hCorr
    rw [hEqI,hEqE] at hCorr
    exact hCorr.symm

/-- Exact return-injectivity on the actual excluded old-material side
of a new critical-child boundary pair, once its normalized rays have
been identified with a genuine inverse sector of the complementary
characteristic sector. A single actual inward child point whose
image misses that inverse sector selects the correct side. -/
theorem actual_excluded_attachment_return_injective {d n:ℕ} (hd:2≤d)
    {c a b:ℂ} {A B P Q:ℝ} {K V S:Set ℂ} {J:ℂ→ℂ}
    (hKG:K⊆V) (hJi:InjOn J V)
    (hConj:∀z∈K,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hCorr:
      (J '' (K∩inside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) P Q∧
       J '' (K∩outside hd c b A B)=filledJuliaSet d a∩outside hd a (J b) P Q)∨
      (J '' (K∩inside hd c b A B)=filledJuliaSet d a∩outside hd a (J b) P Q∧
       J '' (K∩outside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) P Q))
    (hBij:BijOn (criticalIter d a) (inside hd a (J b) P Q) S)
    (hChild:∃w∈K∩inside hd c b A B,criticalIter d a (J w)∉S) :
    J '' (K∩outside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) P Q∧
      InjOn ((criticalIter d c)^[n]) (K∩outside hd c b A B) := by
  obtain ⟨w,hw,hwS⟩:=hChild
  have hEq:J '' (K∩outside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) P Q:=by
    rcases hCorr with h|h
    · have e:J w∈J '' (K∩inside hd c b A B):=mem_image_of_mem _ hw
      rw [h.1] at e
      exact (hwS (hBij.mapsTo e.2)).elim
    · exact h.2
  refine ⟨hEq,?_⟩
  intro x hx y hy he
  have hxM:J x∈J '' (K∩outside hd c b A B):=mem_image_of_mem _ hx
  have hyM:J y∈J '' (K∩outside hd c b A B):=mem_image_of_mem _ hy
  rw [hEq] at hxM hyM
  have hJf:criticalIter d a (J x)=criticalIter d a (J y):=
    (hConj x hx.1).symm.trans ((congrArg J he).trans (hConj y hy.1))
  exact hJi (hKG hx.1) (hKG hy.1) (hBij.injOn hxM.2 hyM.2 hJf)

end GeneralMultibrot.ActualHybridExcludedAttachment
