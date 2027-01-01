/-
Private general-degree Multibrot. True critical-child inverse exclusion
on every actual parent phase, from the selected reserved value-child
chart and real d inverse raw marks. Both possible endpoint orientations
are handled exactly; no inferred binary labels.
-/
module
public import GeneralMultibrot.ActualRelativeCriticalInverse
public import GeneralMultibrot.ActualShiftedCriticalChildFamily

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualRelativeChildChartImages GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualShiftedCriticalChildFamily GeneralMultibrot.ActualHybridAttachmentInjection
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualHybridRegularLift
noncomputable section
open GeneralMultibrot.ActualRelativeCriticalInverse
namespace GeneralMultibrot.ActualRelativeCriticalInverseFull
set_option maxHeartbeats 2600000

/-- Genuine full critical-child inverse injection with exact source
raw marks. The normalized chart's characteristic side contains the
actual value-child image. The complementary sector therefore misses
the model critical value, so every excluded inverse sector is
univalent. Old-return critical fibers are genuinely noncritical by
the original infinite critical orbit. -/
theorem actual_relative_critical_child_normalized_family {d p q i:ℕ} (hd:2≤d) (hq:2≤q) (hi:i<p)
    {c a y:ℂ} (hc:c∈RepellingInfinite d) (ha:a∈multibrotSet d) (hPer:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    {J:ℂ→ℂ} {V0:Set ℂ}
    (hJc:ContinuousOn J Lold.V) (hJi:InjOn J Lold.V)
    (hOpen:∀ W:Set ℂ,IsOpen W→W⊆Lold.V→IsOpen (J '' W))
    (hVo:IsOpen V0) (hKV:littleFill Lold⊆V0) (hVU:V0⊆Lold.U)
    (hConj:∀w∈V0,J ((criticalIter d c)^[p] w)=criticalIter d a (J w))
    (hImg:J '' littleFill Lold=filledJuliaSet d a)
    {A B H:ℝ} (hA:A∈landingAngles d hd c y) (hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(p*q))=phaseAngle B)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    {W W':Set ℂ} (M0:MarkedStrip hd c (q*p-i) y A B H ((criticalIter d c)^[i+1] '' littleFill Lnew) W)
    (M1:MarkedStrip hd c (q*p-((q-1)*p+i)) y A B H ((criticalIter d c)^[(q-1)*p+i+1] '' littleFill Lnew) W')
    {r:Fin d} (hr:M0.x r=(criticalIter d c)^[i] y)
    {K V:Set ℂ} (hKcomp:IsCompact K) (hKG:K⊆filledJuliaSet d c)
    (hKsub:K⊆V) (hV:IsOpen V)
    (hGK:MapsTo ((criticalIter d c)^[p-i-1]) K (littleFill Lold))
    (hJ'c:ContinuousOn (J∘((criticalIter d c)^[p-i-1])) V)
    (hJ'i:InjOn (J∘((criticalIter d c)^[p-i-1])) V)
    (hJ'o:∀W:Set ℂ,IsOpen W→W⊆V→IsOpen ((J∘((criticalIter d c)^[p-i-1])) '' W))
    (hJ'img:(J∘((criticalIter d c)^[p-i-1])) '' K=filledJuliaSet d a)
    (hBack:∀z∈K,∀ᶠ w in 𝓝 z,(criticalIter d c)^[p] w∈K→w∈K)
    (hC0:((criticalIter d c)^[i+1] '' littleFill Lnew)⊆K)
    (hC1:((criticalIter d c)^[(q-1)*p+i+1] '' littleFill Lnew)⊆K)
    (hbC1:(criticalIter d c)^[i] y∈(criticalIter d c)^[(q-1)*p+i+1] '' littleFill Lnew)
    (hCne:(((criticalIter d c)^[(q-1)*p+i+1] '' littleFill Lnew)\{(criticalIter d c)^[i] y}).Nonempty)
    (hBne:J ((criticalIter d c)^[p-1] y)≠a)
    {P Q:ℝ} (hPQ:P<Q) (hQ1:Q<P+1)
    (hP:P∈landingAngles d hd a (J ((criticalIter d c)^[p-1] y)))
    (hQ:Q∈landingAngles d hd a (J ((criticalIter d c)^[p-1] y)))
    (haS:a∈inside hd a (J ((criticalIter d c)^[p-1] y)) P Q)
    (hChart:(J∘((criticalIter d c)^[p-i-1])) '' (K∩inside hd c ((criticalIter d c)^[i] y) (M0.L r) (M0.R r))=
      filledJuliaSet d a∩inside hd a (J ((criticalIter d c)^[p-1] y)) P Q)
    (hU:(criticalIter d c)^[i] y∈closure (K∩inside hd c ((criticalIter d c)^[i] y) (M0.L r) (M0.R r)))
    (hW:(criticalIter d c)^[i] y∈closure (K∩outside hd c ((criticalIter d c)^[i] y) (M0.L r) (M0.R r)))
    (hEnds:
     (Tendsto (fun t=>globalPhi d hd a (J ((criticalIter d c)^[p-i-1] (physicalStrip hd c (t,M0.L r))))) (𝓝[>] 0) (𝓝 (phaseAngle P))∧
      Tendsto (fun t=>globalPhi d hd a (J ((criticalIter d c)^[p-i-1] (physicalStrip hd c (t,M0.R r))))) (𝓝[>] 0) (𝓝 (phaseAngle Q)))∨
     (Tendsto (fun t=>globalPhi d hd a (J ((criticalIter d c)^[p-i-1] (physicalStrip hd c (t,M0.L r))))) (𝓝[>] 0) (𝓝 (phaseAngle Q))∧
      Tendsto (fun t=>globalPhi d hd a (J ((criticalIter d c)^[p-i-1] (physicalStrip hd c (t,M0.R r))))) (𝓝[>] 0) (𝓝 (phaseAngle P)))) :
    ∀s,∃ S:Set ℂ,
      (J∘((criticalIter d c)^[p-i-1])) '' (K∩outside hd c (M1.x s) (M1.L s) (M1.R s))=filledJuliaSet d a∩S∧
      BijOn (criticalIter d a) S (inside hd a (J ((criticalIter d c)^[p-1] y)) Q (P+1))∧
      InjOn ((criticalIter d c)^[p]) (K∩outside hd c (M1.x s) (M1.L s) (M1.R s)) := by
  let f:=criticalIter d c
  let k:=p-i-1
  let b:=f^[i] y
  let C0:=f^[i+1] '' littleFill Lnew
  let C1:=f^[(q-1)*p+i+1] '' littleFill Lnew
  let J':=J∘f^[k]
  let U0:=M0.L r
  let W0:=M0.R r
  have hp:0<p:=hPer.1
  have hPper:ExactPeriodicPoint d c b p:=exact_periodic_shift hPer i
  have hNo:∀j:ℕ,criticalOrbit d c j≠b:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hp
    (by simpa only [orbitPoint,iterate_zero,id_eq] using hPper.periodic.2)
  have hAllReg (m:ℕ) {z:ℂ} (hz:f^[m] z=b):cycleMultiplier d c z m≠0:=
    regular_fiber_of_no_critical_orbit hd (fun j _=>hNo j) hz
  have hLongReg:cycleMultiplier d c b (q*p-i)≠0:=by
    have e:ExactPeriodicPoint d c (f^[q*p-i] b) p:=exact_periodic_shift hPper _
    have hAvo:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hp
      (by simpa only [orbitPoint,iterate_zero,id_eq] using e.periodic.2)
    exact regular_fiber_of_no_critical_orbit hd (fun j _=>hAvo j) rfl
  have ⟨hF,hLift⟩:=actual_critical_child_targets_reserved_value_pair hd hp hq hi hc.1 hA hB
    (by simpa only [Nat.mul_comm q p] using hAP) (by simpa only [Nat.mul_comm q p] using hBP)
    M0 M1 hr hLongReg
  have hFR:∀s,f^[p] (M1.x s)=b:=fun s=>(hF s).trans hr
  have hRegular:∀s,deriv (f^[p]) (M1.x s)≠0:=by
    intro s
    rw [deriv_iterate_eq_cycleMultiplier]
    exact hAllReg p (hFR s)
  have hKx(s:Fin d):M1.x s∈K:=by
    have hx:M1.x s∈range M1.x:=mem_range_self _
    rw [M1.filled_fiber] at hx
    exact hC1 hx.1
  have hCN(s:Fin d):(C1\{M1.x s}).Nonempty:=by
    by_cases he:M1.x s=b
    · rw [he];exact hCne
    · exact ⟨b,hbC1,Ne.symm he⟩
  have hGb:J' b=J (f^[p-1] y):=by
    change J (f^[k] (f^[i] y))=_
    rw [←iterate_add_apply,show k+i=p-1 by dsimp [k];omega]
  have hG:NextGap (landingAngles d hd c b) U0 W0:=by
    change NextGap (landingAngles d hd c ((criticalIter d c)^[i] y)) _ _
    rw [←hr];exact (M0.pair_gap r).1
  have hG1:W0<U0+1:=(M0.pair_gap r).2
  have hyRep:=hc.2.1 _ _ hPer.periodic
  have hM0per (X:ℝ) (hX:X∈landingAngles d hd c b):(phaseAngle X)^(d^(p*q))=phaseAngle X:=
    (actual_orbit_angle_exact_period hd hc.1 hPer (norm_ne_zero_iff.1 ((zero_lt_one.trans hyRep).ne'))
      (Nat.mul_pos hp (by omega)) hA hAP hAM i hX).1
  have hUper:=hM0per U0 hG.1
  have hWper:=hM0per W0 hG.2.1
  have hP':P∈landingAngles d hd a (J' b):=by rwa [hGb]
  have hQ':Q∈landingAngles d hd a (J' b):=by rwa [hGb]
  have hP1:P+1∈landingAngles d hd a (J' b):=by simpa using landingAngles_add_int hP' 1
  have hP1turn:phaseAngle (P+1)=phaseAngle P:=by simpa using phaseAngle_add_int P 1
  have haS':a∈inside hd a (J' b) P Q:=by rwa [hGb]
  have haOpp:a∉inside hd a (J' b) Q (P+1):=by
    have hPL:Tendsto (fun t=>physicalStrip hd a (t,P)) (𝓝[>] 0) (𝓝 (J' b)):=by simp only [physicalStrip_eq_angle_ray];exact hP'
    have hQL:Tendsto (fun t=>physicalStrip hd a (t,Q)) (𝓝[>] 0) (𝓝 (J' b)):=by simp only [physicalStrip_eq_angle_ray];exact hQ'
    obtain ⟨_,_,hDis,_,_,_⟩:=dynamical_ray_pair_two_components hd ha hPQ hQ1 hPL hQL
    rw [inside_swap]
    exact fun he=>disjoint_left.1 hDis haS' he
  have hCM:MapsTo (f^[p]) C1 (insert b (K∩inside hd c b U0 W0)):=by
    intro z hz
    have hZ:=actual_critical_child_maps_value_child (i:=i) (by omega:0<q) Lnew hz
    change f^[p] z∈C0 at hZ
    by_cases he:f^[p] z=b
    · exact mem_insert_iff.2 (Or.inl he)
    · apply mem_insert_iff.2
      right
      refine ⟨hC0 hZ,?_⟩
      change f^[p] z∈inside hd c ((criticalIter d c)^[i] y) U0 W0
      rw [←hr]
      exact M0.puncture_inward r ⟨hZ,by rw [hr];exact he⟩
  have hChart':J' '' (K∩inside hd c b U0 W0)=filledJuliaSet d a∩inside hd a (J' b) P Q:=by
    rw [hGb];exact hChart
  have hChild:=actual_child_image_avoids_marked_complement hd ha hPQ hQ1 hP' hQ' hCM hChart'
  have hRun {X Z:ℝ} (hXZ:X<Z) (hZ1:Z<X+1)
      (hX:X∈landingAngles d hd c b) (hZ:Z∈landingAngles d hd c b)
      (hXP:(phaseAngle X)^(d^(p*q))=phaseAngle X) (hZP:(phaseAngle Z)^(d^(p*q))=phaseAngle Z)
      (hXL:Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,X)))) (𝓝[>] 0) (𝓝 (phaseAngle Q)))
      (hZL:Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,Z)))) (𝓝[>] 0) (𝓝 (phaseAngle (P+1))))
      (hXu:b∈closure (K∩inside hd c b X Z)) (hZw:b∈closure (K∩outside hd c b X Z))
      (hLifts:∀s,((phaseAngle (M1.L s))^(d^p)=phaseAngle X∧(phaseAngle (M1.R s))^(d^p)=phaseAngle Z)∨
        ((phaseAngle (M1.L s))^(d^p)=phaseAngle Z∧(phaseAngle (M1.R s))^(d^p)=phaseAngle X)) :
      ∀s,∃ S:Set ℂ,J' '' (K∩outside hd c (M1.x s) (M1.L s) (M1.R s))=filledJuliaSet d a∩S∧
        BijOn (criticalIter d a) S (inside hd a (J' b) Q (P+1))∧
        InjOn (f^[p]) (K∩outside hd c (M1.x s) (M1.L s) (M1.R s)):=by
    have hJb:J (f^[k] b)≠a:=by change J' b≠a;rw [hGb];exact hBne
    have hFam:=actual_shifted_critical_child_inverse_family (k:=k) hd hp (by omega:0<q) hc.1 ha Lold
      hJc hJi hOpen hVo hKV hVU hConj hImg hKcomp hKG hKsub hV hGK hJ'c hJ'i hJ'o hJ'img hJb
      hXZ hZ1 hX hZ hXP hZP hQ1 (by linarith [hPQ]:P+1<Q+1) hQ' hP1 hXL hZL haOpp hXu hZw
      M1 hC1 hCN (fun s=>hBack _ (hKx s)) hFR hRegular hLifts hChild
    exact hFam
  change ∀s,∃ S:Set ℂ,J' '' (K∩outside hd c (M1.x s) (M1.L s) (M1.R s))=filledJuliaSet d a∩S∧
    BijOn (criticalIter d a) S (inside hd a (J (f^[p-1] y)) Q (P+1))∧
    InjOn (f^[p]) (K∩outside hd c (M1.x s) (M1.L s) (M1.R s))
  rw [←hGb]
  rcases hEnds with ⟨hUP,hWQ⟩|⟨hUQ,hWP⟩
  · have hU1:U0+1∈landingAngles d hd c b:=by simpa using landingAngles_add_int hG.1 1
    have hTurn:phaseAngle (U0+1)=phaseAngle U0:=by simpa using phaseAngle_add_int U0 1
    have hUL:Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,U0+1)))) (𝓝[>] 0) (𝓝 (phaseAngle (P+1))):=by
      rw [hP1turn]
      have he(t:ℝ):physicalStrip hd c (t,U0+1)=physicalStrip hd c (t,U0):=by
        simpa using ActualTubeSheetSelection.physical_turn hd c t U0 1
      simpa only [he,J',Function.comp_apply,f,k,U0] using hUP
    have hSwapU:b∈closure (K∩inside hd c b W0 (U0+1)):=by rwa [inside_swap]
    have hSwapW:b∈closure (K∩outside hd c b W0 (U0+1)):=by rwa [outside_swap]
    exact hRun hG1 (by linarith [hG.2.2.1]:U0+1<W0+1) hG.2.1 hU1 hWper (by rw [hTurn];exact hUper)
      hWQ hUL hSwapU hSwapW (fun s=>by rw [hTurn];exact (hLift s).symm)
  · have hWL:Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,W0)))) (𝓝[>] 0) (𝓝 (phaseAngle (P+1))):=by
      rwa [hP1turn]
    exact hRun hG.2.2.1 hG1 hG.1 hG.2.1 hUper hWper hUQ hWL hU hW hLift

end GeneralMultibrot.ActualRelativeCriticalInverseFull
