/-
Private general-degree Multibrot.
Exact intermediate parent-phase attachment injection. The true
noncritical physical tail transports both marked ray germs and the
open hybrid chart, so no critical-zero source is falsely assumed
at a positive residue.
-/
module
public import GeneralMultibrot.ActualHybridAttachmentInjection
public import GeneralMultibrot.ActualHybridPositivePhaseChart
public import GeneralMultibrot.ActualRegularAttachmentSides
public import GeneralMultibrot.ActualHybridMarkedInverseSectors
public import GeneralMultibrot.ActualHybridExcludedAttachment
public import GeneralMultibrot.ActualFixedSectorComplements

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRegularAttachmentSides
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualHybridMarkedInverseSectors GeneralMultibrot.ActualHybridExcludedAttachment
noncomputable section
open GeneralMultibrot.ActualHybridAttachmentInjection GeneralMultibrot.ActualHybridPositivePhaseChart
open GeneralMultibrot.ActualLandingPhasePeriod
namespace GeneralMultibrot.ActualPositivePhaseAttachment
set_option maxHeartbeats 2300000

theorem actual_marked_pair_two_sided_of_approach_set {d n:ℕ} (hd:2≤d)
    {c b z:ℂ} (hc:c∈multibrotSet d) {K:Set ℂ}
    (hKG:K⊆filledJuliaSet d c)
    (hBack:∀ᶠ w in 𝓝 z,(criticalIter d c)^[n] w∈K→w∈K)
    (hF:(criticalIter d c)^[n] z=b)
    (hReg:deriv ((criticalIter d c)^[n]) z≠0)
    {A B α β:ℝ} (hAB:A<B) (hB1:B<A+1) (hαβ:α<β) (hβ1:β<α+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hα:α∈landingAngles d hd c z) (hβ:β∈landingAngles d hd c z)
    (hLift:((phaseAngle α)^(d^n)=phaseAngle A∧(phaseAngle β)^(d^n)=phaseAngle B)∨
      ((phaseAngle α)^(d^n)=phaseAngle B∧(phaseAngle β)^(d^n)=phaseAngle A))
    (hU:b∈closure (K∩inside hd c b A B))
    (hW:b∈closure (K∩outside hd c b A B)) :
    z∈closure (K∩inside hd c z α β)∧
      z∈closure (K∩outside hd c z α β) := by
  let D:ℝ:=(d:ℝ)^n
  have hDirect {X Y:ℝ} (hXY:X<Y) (hY1:Y<X+1)
      (hX:X∈landingAngles d hd c b) (hY:Y∈landingAngles d hd c b)
      (hαX:(phaseAngle α)^(d^n)=phaseAngle X) (hβY:(phaseAngle β)^(d^n)=phaseAngle Y)
      (hU':b∈closure (K∩inside hd c b X Y))
      (hW':b∈closure (K∩outside hd c b X Y)) :
      z∈closure (K∩inside hd c z α β)∧
      z∈closure (K∩outside hd c z α β) := by
    have hPhase:phaseAngle (D*α)=phaseAngle X:=by
      rw [show D=((d^n:ℕ):ℝ) by simp [D],phaseAngle_pow];exact hαX
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp hPhase
    let R:=Y+(k:ℝ)
    have hR:D*α<R:=by rw [hk];dsimp [R];linarith
    have hR1:R<D*α+1:=by rw [hk];dsimp [R];linarith
    have hβR:phaseAngle (D*β)=phaseAngle R:=by
      rw [show D=((d^n:ℕ):ℝ) by simp [D],phaseAngle_pow,show R=Y+(k:ℝ) from rfl,phaseAngle_add_int];exact hβY
    have hDα:D*α∈landingAngles d hd c b:=by rw [hk];exact landingAngles_add_int hX k
    have hRland:R∈landingAngles d hd c b:=landingAngles_add_int hY k
    have hSU:inside hd c b (D*α) R=inside hd c b X Y:=by rw [hk,show R=Y+(k:ℝ) from rfl,inside_shift]
    have hSW:outside hd c b (D*α) R=outside hd c b X Y:=by rw [hk,show R=Y+(k:ℝ) from rfl,outside_shift]
    have hU0:b∈closure (K∩inside hd c b (D*α) R):=by rwa [hSU]
    have hW0:b∈closure (K∩outside hd c b (D*α) R):=by rwa [hSW]
    exact actual_regular_pair_two_sided_pullback hd hc hαβ hβ1 hR hR1 hβR hα hβ hDα hRland hF hReg hKG hBack hU0 hW0
  rcases hLift with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact hDirect hAB hB1 hA hB h1 h2 hU hW
  · have hA1:A+1∈landingAngles d hd c b:=by simpa using landingAngles_add_int hA 1
    have hTurn:phaseAngle (A+1)=phaseAngle A:=by simpa using phaseAngle_add_int A 1
    exact hDirect hB1 (show A+1<B+1 by linarith) hB hA1 h1 (hTurn.symm ▸ h2)
      (by rwa [inside_swap]) (by rwa [outside_swap])

/-- A genuine ray image under a finite global iterate, with its real
angle representative and exact actual landing retained. -/
theorem actual_shifted_angle_lands {d k:ℕ} (hd:2≤d) {c z:ℂ}
    (hc:c∈multibrotSet d) {A:ℝ} (hA:A∈landingAngles d hd c z) :
    (d:ℝ)^k*A∈landingAngles d hd c ((criticalIter d c)^[k] z) := by
  have e:=image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) k hA
  change Tendsto (rayPt _ c (phaseAngle ((d:ℝ)^k*A))) _ _
  rw [show (d:ℝ)^k=((d^k:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
  exact e

theorem actual_shifted_phase_power {d k m:ℕ} {A B:ℝ}
    (h:(phaseAngle A)^m=phaseAngle B) :
    (phaseAngle ((d:ℝ)^k*A))^m=phaseAngle ((d:ℝ)^k*B) := by
  rw [show (d:ℝ)^k=((d^k:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,phaseAngle_pow,←pow_mul,
    mul_comm (d^k) m,pow_mul,h]

/-- Marked inverse-sector transfer through an arbitrary nonnegative
physical residue-tail length k. All phase-limit transport is the
actual iterate of real external rays; no ad hoc tuning assumption. -/
theorem actual_shifted_hybrid_marked_inverse_sector {d n q k:ℕ} (hd:2≤d)
    (hn:0<n) (hq:0<q) {c a b z:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    (L:LittleReturn d c n) {J:ℂ→ℂ} {V0:Set ℂ}
    (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀w∈V0,J ((criticalIter d c)^[n] w)=criticalIter d a (J w))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    (hz:(criticalIter d c)^[k] z∈littleFill L)
    (hF:(criticalIter d c)^[n] z=b) (hbca:J ((criticalIter d c)^[k] b)≠a)
    {A B P Q α β:ℝ}
    (hAP:(phaseAngle A)^(d^(n*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(n*q))=phaseAngle B)
    (hα:α∈landingAngles d hd c z) (hβ:β∈landingAngles d hd c z)
    (hαP:(phaseAngle α)^(d^n)=phaseAngle A)
    (hβP:(phaseAngle β)^(d^n)=phaseAngle B)
    (hPQ:P<Q) (hQ1:Q<P+1)
    (hP:P∈landingAngles d hd a (J ((criticalIter d c)^[k] b)))
    (hQ:Q∈landingAngles d hd a (J ((criticalIter d c)^[k] b)))
    (hAL:Tendsto (fun t=>globalPhi d hd a (J ((criticalIter d c)^[k] (physicalStrip hd c (t,A))))) (𝓝[>] 0) (𝓝 (phaseAngle P)))
    (hBL:Tendsto (fun t=>globalPhi d hd a (J ((criticalIter d c)^[k] (physicalStrip hd c (t,B))))) (𝓝[>] 0) (𝓝 (phaseAngle Q)))
    (hS:a∉inside hd a (J ((criticalIter d c)^[k] b)) P Q) :
    ∃ j:ℤ,
      let p:ℝ:=(P+(j:ℝ))/d
      let r:ℝ:=(Q+(j:ℝ))/d
      p<r ∧ r<p+1∧p∈landingAngles d hd a (J ((criticalIter d c)^[k] z))∧
      r∈landingAngles d hd a (J ((criticalIter d c)^[k] z))∧
      Tendsto (fun t=>globalPhi d hd a (J ((criticalIter d c)^[k] (physicalStrip hd c (t,α))))) (𝓝[>] 0) (𝓝 (phaseAngle p))∧
      Tendsto (fun t=>globalPhi d hd a (J ((criticalIter d c)^[k] (physicalStrip hd c (t,β))))) (𝓝[>] 0) (𝓝 (phaseAngle r))∧
      BijOn (criticalIter d a) (inside hd a (J ((criticalIter d c)^[k] z)) p r)
        (inside hd a (J ((criticalIter d c)^[k] b)) P Q) := by
  let f:=criticalIter d c
  let D:ℝ:=(d:ℝ)^k
  have hF':f^[n] (f^[k] z)=f^[k] b:=by
    rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply];exact congrArg (f^[k]) hF
  obtain ⟨j,hpr,hr1,hp,hr,hαL,hβL,hBij⟩:=actual_hybrid_marked_inverse_sector hd hn hq hc ha L
    hJc hJi hVo hKV hVU hConj hImg hz hF' hbca
    (actual_shifted_phase_power (k:=k) hAP) (actual_shifted_phase_power (k:=k) hBP)
    (actual_shifted_angle_lands (k:=k) hd hc hα) (actual_shifted_angle_lands (k:=k) hd hc hβ)
    (actual_shifted_phase_power (k:=k) hαP) (actual_shifted_phase_power (k:=k) hβP)
    hPQ hQ1 hP hQ ((actual_shifted_phase_limit_iff (k:=k) hd hc J A).1 hAL)
    ((actual_shifted_phase_limit_iff (k:=k) hd hc J B).1 hBL) hS
  exact ⟨j,hpr,hr1,hp,hr,((actual_shifted_phase_limit_iff (k:=k) hd hc J α).2 hαL),
    ((actual_shifted_phase_limit_iff (k:=k) hd hc J β).2 hβL),hBij⟩

/-- True marked excluded-side injectivity at a shifted parent phase
whose actual open chart is the old chart composed with the noncritical
tail. Its filled set and local backward invariance are genuine
physical data supplied by actual_positive_phase_chart. -/
theorem actual_shifted_critical_child_excluded_injection {d n q k:ℕ} (hd:2≤d)
    (hn:0<n) (hq:0<q) {c a b z:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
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
    (hz:z∈K) (hBack:∀ᶠ w in 𝓝 z,(criticalIter d c)^[n] w∈K→w∈K) (hF:(criticalIter d c)^[n] z=b) (hReg:deriv ((criticalIter d c)^[n]) z≠0)
    (hbca:J ((criticalIter d c)^[k] b)≠a)
    {A B P Q α β:ℝ} (hAB:A<B) (hB1:B<A+1) (hαβ:α<β) (hβ1:β<α+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hAP:(phaseAngle A)^(d^(n*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(n*q))=phaseAngle B)
    (hα:α∈landingAngles d hd c z) (hβ:β∈landingAngles d hd c z)
    (hLift:((phaseAngle α)^(d^n)=phaseAngle A∧(phaseAngle β)^(d^n)=phaseAngle B)∨
      ((phaseAngle α)^(d^n)=phaseAngle B∧(phaseAngle β)^(d^n)=phaseAngle A))
    (hPQ:P<Q) (hQ1:Q<P+1)
    (hP:P∈landingAngles d hd a (J ((criticalIter d c)^[k] b)))
    (hQ:Q∈landingAngles d hd a (J ((criticalIter d c)^[k] b)))
    (hAL:Tendsto (fun t=>globalPhi d hd a (J ((criticalIter d c)^[k] (physicalStrip hd c (t,A))))) (𝓝[>] 0) (𝓝 (phaseAngle P)))
    (hBL:Tendsto (fun t=>globalPhi d hd a (J ((criticalIter d c)^[k] (physicalStrip hd c (t,B))))) (𝓝[>] 0) (𝓝 (phaseAngle Q)))
    (hS:a∉inside hd a (J ((criticalIter d c)^[k] b)) P Q)
    (hU:b∈closure (K∩inside hd c b A B))
    (hW:b∈closure (K∩outside hd c b A B))
    (hChild:∃w∈K∩inside hd c z α β,J ((criticalIter d c)^[k] ((criticalIter d c)^[n] w))∉inside hd a (J ((criticalIter d c)^[k] b)) P Q) :
    ∃ p r:ℝ,
      (J∘((criticalIter d c)^[k])) '' (K∩outside hd c z α β)=
        filledJuliaSet d a∩inside hd a (J ((criticalIter d c)^[k] z)) p r ∧
      BijOn (criticalIter d a) (inside hd a (J ((criticalIter d c)^[k] z)) p r)
        (inside hd a (J ((criticalIter d c)^[k] b)) P Q)∧
      InjOn ((criticalIter d c)^[n]) (K∩outside hd c z α β) := by
  let J':=J∘((criticalIter d c)^[k])
  have hConj':∀w∈K,J' ((criticalIter d c)^[n] w)=criticalIter d a (J' w):=by
    intro w hw
    change J (((criticalIter d c)^[k]) (((criticalIter d c)^[n]) w))=_
    rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply]
    exact hConj _ (hKV (hGK hw))
  obtain ⟨hZu,hZw⟩:=actual_marked_pair_two_sided_of_approach_set hd hc hKG hBack hF hReg hAB hB1 hαβ hβ1
    hA hB hα hβ hLift hU hW
  have hPhys:(K∩inside hd c z α β).Nonempty∧(K∩outside hd c z α β).Nonempty:=by
    obtain ⟨u,hu,_⟩:=Metric.mem_closure_iff.mp hZu 1 zero_lt_one
    obtain ⟨v,hv,_⟩:=Metric.mem_closure_iff.mp hZw 1 zero_lt_one
    exact ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  have hInv:∃ p r:ℝ,p<r∧r<p+1∧p∈landingAngles d hd a (J' z)∧r∈landingAngles d hd a (J' z)∧
      ((Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,α)))) (𝓝[>] 0) (𝓝 (phaseAngle p))∧
        Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,β)))) (𝓝[>] 0) (𝓝 (phaseAngle r)))∨
       (Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,α)))) (𝓝[>] 0) (𝓝 (phaseAngle r))∧
        Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,β)))) (𝓝[>] 0) (𝓝 (phaseAngle p))))∧
      BijOn (criticalIter d a) (inside hd a (J' z) p r) (inside hd a (J ((criticalIter d c)^[k] b)) P Q):=by
    rcases hLift with ⟨h1,h2⟩|⟨h1,h2⟩
    · obtain ⟨j,hpr,hr1,hp,hr,hαL,hβL,hBij⟩:=actual_shifted_hybrid_marked_inverse_sector (k:=k) hd hn hq hc ha L hJc hJi hVo hKV hVU hConj hImg (hGK hz) hF hbca hAP hBP
        hα hβ h1 h2 hPQ hQ1 hP hQ hAL hBL hS
      exact ⟨_,_,hpr,hr1,hp,hr,Or.inl ⟨hαL,hβL⟩,hBij⟩
    · obtain ⟨j,hpr,hr1,hp,hr,hβL,hαL,hBij⟩:=actual_shifted_hybrid_marked_inverse_sector (k:=k) hd hn hq hc ha L hJc hJi hVo hKV hVU hConj hImg (hGK hz) hF hbca hAP hBP
        hβ hα h2 h1 hPQ hQ1 hP hQ hAL hBL hS
      exact ⟨_,_,hpr,hr1,hp,hr,Or.inr ⟨hαL,hβL⟩,hBij⟩
  obtain ⟨p,r,hpr,hr1,hp,hr,hLimits,hBij⟩:=hInv
  have hCorr:=actual_unordered_hybrid_sector_correspondence hd hc ha hαβ hβ1 hpr hr1 hα hβ
    hKcomp hz hKG hV hKsub hJ'c hJ'i hJ'o hJ'img hp hr hLimits hPhys
  have hChild':∃w∈K∩inside hd c z α β,criticalIter d a (J' w)∉inside hd a (J ((criticalIter d c)^[k] b)) P Q:=by
    obtain ⟨w,hw,hwF⟩:=hChild
    refine ⟨w,hw,?_⟩
    rwa [←hConj' w hw.1]
  obtain ⟨hEq,hInj⟩:=actual_excluded_attachment_return_injective hd hKsub hJ'i hConj' hCorr hBij hChild'
  exact ⟨p,r,hEq,hBij,hInj⟩

end GeneralMultibrot.ActualPositivePhaseAttachment
