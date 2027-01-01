/-
Private general-degree Multibrot. Full actual d-branch inverse
excluded-sector family at a critical child of any shifted old
parent phase. This integrates the checked open hybrid chart,
regular preperiodic ray correspondence, actual child material
witness, and genuine inverse return injectivity over all d marks.
-/
module
public import GeneralMultibrot.ActualCompleteRawStrip
public import GeneralMultibrot.ActualPositivePhaseAttachment

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualPositivePhaseAttachment GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualHybridAttachmentInjection
noncomputable section
namespace GeneralMultibrot.ActualShiftedCriticalChildFamily
set_option maxHeartbeats 1700000

/-- A true image child contained in the actual characteristic side
has no point in its complementary normalized sector, including the
common divider itself. This is the uniform witness premise for the
full family of marked prevertices. -/
theorem actual_child_image_avoids_marked_complement {d n:ℕ} (hd:2≤d) {c a b:ℂ}
    (ha:a∈multibrotSet d) {A B P Q:ℝ}
    (hPQ:P<Q) (hQ1:Q<P+1)
    {J:ℂ→ℂ} (hP:P∈landingAngles d hd a (J b)) (hQ:Q∈landingAngles d hd a (J b))
    {C K:Set ℂ} (hImage:MapsTo ((criticalIter d c)^[n]) C (insert b (K∩inside hd c b A B)))
    (hChart:J '' (K∩inside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) P Q) :
    ∀ w∈C,J ((criticalIter d c)^[n] w)∉inside hd a (J b) Q (P+1) := by
  intro w hw
  rw [inside_swap]
  have hPL:Tendsto (fun t=>physicalStrip hd a (t,P)) (𝓝[>] 0) (𝓝 (J b)):=by
    simp only [physicalStrip_eq_angle_ray];exact hP
  have hQL:Tendsto (fun t=>physicalStrip hd a (t,Q)) (𝓝[>] 0) (𝓝 (J b)):=by
    simp only [physicalStrip_eq_angle_ray];exact hQ
  obtain ⟨_,_,hDis,_,_,_⟩:=dynamical_ray_pair_two_components hd ha hPQ hQ1 hPL hQL
  rcases mem_insert_iff.1 (hImage hw) with h|h
  · rw [h]
    have hbCut:J b∈cut hd a (J b) P Q:=Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
    exact fun e=>connectedComponentIn_subset _ _ e hbCut
  · have e:J ((criticalIter d c)^[n] w)∈J '' (K∩inside hd c b A B):=mem_image_of_mem J h
    rw [hChart] at e
    exact fun hz=>disjoint_left.1 hDis e.2 hz

/-- Every real boundary prevertex of the actual critical-child strip
has a whole corresponding normalized inverse excluded sector. A
single true child-material image exclusion selects the correct side
for ALL d prevertices, including the common marked divider itself. -/
theorem actual_shifted_critical_child_inverse_family {d n q k m:ℕ} (hd:2≤d)
    (hn:0<n) (hq:0<q) {c a b v:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    (L:LittleReturn d c n) {J:ℂ→ℂ} {V0:Set ℂ}
    (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hOpen:∀ W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W))
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀w∈V0,J ((criticalIter d c)^[n] w)=criticalIter d a (J w))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    {K V:Set ℂ} (hKcomp:IsCompact K) (hKG:K⊆filledJuliaSet d c)
    (hKsub:K⊆V) (hV:IsOpen V)
    (hGK:MapsTo ((criticalIter d c)^[k]) K (littleFill L))
    (hJ'c:ContinuousOn (J∘((criticalIter d c)^[k])) V)
    (hJ'i:InjOn (J∘((criticalIter d c)^[k])) V)
    (hJ'o:∀W:Set ℂ,IsOpen W→W⊆V→IsOpen ((J∘((criticalIter d c)^[k])) '' W))
    (hJ'img:(J∘((criticalIter d c)^[k])) '' K=filledJuliaSet d a)
    (hbca:J ((criticalIter d c)^[k] b)≠a)
    {A B P Q L0 R0 H:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hAP:(phaseAngle A)^(d^(n*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(n*q))=phaseAngle B)
    (hPQ:P<Q) (hQ1:Q<P+1)
    (hP:P∈landingAngles d hd a (J ((criticalIter d c)^[k] b)))
    (hQ:Q∈landingAngles d hd a (J ((criticalIter d c)^[k] b)))
    (hAL:Tendsto (fun t=>globalPhi d hd a (J ((criticalIter d c)^[k] (physicalStrip hd c (t,A))))) (𝓝[>] 0) (𝓝 (phaseAngle P)))
    (hBL:Tendsto (fun t=>globalPhi d hd a (J ((criticalIter d c)^[k] (physicalStrip hd c (t,B))))) (𝓝[>] 0) (𝓝 (phaseAngle Q)))
    (hS:a∉inside hd a (J ((criticalIter d c)^[k] b)) P Q)
    (hU:b∈closure (K∩inside hd c b A B))
    (hW:b∈closure (K∩outside hd c b A B))
    {C W:Set ℂ} (M:MarkedStrip hd c m v L0 R0 H C W)
    (hCK:C⊆K) (hCne:∀r,(C\{M.x r}).Nonempty)
    (hBack:∀r,∀ᶠ w in 𝓝 (M.x r),(criticalIter d c)^[n] w∈K→w∈K)
    (hF:∀r,(criticalIter d c)^[n] (M.x r)=b)
    (hReg:∀r,deriv ((criticalIter d c)^[n]) (M.x r)≠0)
    (hLift:∀r,((phaseAngle (M.L r))^(d^n)=phaseAngle A∧(phaseAngle (M.R r))^(d^n)=phaseAngle B)∨
      ((phaseAngle (M.L r))^(d^n)=phaseAngle B∧(phaseAngle (M.R r))^(d^n)=phaseAngle A))
    (hChild:∀w∈C,J ((criticalIter d c)^[k] ((criticalIter d c)^[n] w))∉inside hd a (J ((criticalIter d c)^[k] b)) P Q) :
    ∀r,∃ S:Set ℂ,
      (J∘((criticalIter d c)^[k])) '' (K∩outside hd c (M.x r) (M.L r) (M.R r))=filledJuliaSet d a∩S∧
      BijOn (criticalIter d a) S (inside hd a (J ((criticalIter d c)^[k] b)) P Q)∧
      InjOn ((criticalIter d c)^[n]) (K∩outside hd c (M.x r) (M.L r) (M.R r)) := by
  intro r
  have hz:M.x r∈C:=by
    have e:M.x r∈range M.x:=mem_range_self _
    rw [M.filled_fiber] at e
    exact e.1
  have hWitness:∃w∈K∩inside hd c (M.x r) (M.L r) (M.R r),
      J ((criticalIter d c)^[k] ((criticalIter d c)^[n] w))∉inside hd a (J ((criticalIter d c)^[k] b)) P Q:=by
    obtain ⟨w,hw⟩:=hCne r
    exact ⟨w,⟨hCK hw.1,M.puncture_inward r hw⟩,hChild w hw.1⟩
  have hGap:=M.pair_gap r
  obtain ⟨p,s,hEq,hBij,hInj⟩:=actual_shifted_critical_child_excluded_injection hd hn hq hc ha L hJc hJi hOpen hVo hKV hVU hConj hImg
    hKcomp hKG hKsub hV hGK hJ'c hJ'i hJ'o hJ'img (hCK hz) (hBack r) (hF r) (hReg r) hbca
    hAB hB1 hGap.1.2.2.1 hGap.2 hA hB hAP hBP hGap.1.1 hGap.1.2.1 (hLift r)
    hPQ hQ1 hP hQ hAL hBL hS hU hW hWitness
  exact ⟨inside hd a (J ((criticalIter d c)^[k] (M.x r))) p s,hEq,hBij,hInj⟩

end GeneralMultibrot.ActualShiftedCriticalChildFamily
