/-
Private general-degree Multibrot. Normalize the genuine reserved raw
value-child pair at the true relative critical residue, then transfer
its unordered endpoints to every prior actual residue by the exact
global phase-power identity. The model sector is genuinely selected
by the physical old-return critical value and its opposite child.
-/
module
public import GeneralMultibrot.ActualRelativeMarkedChildGeometry
public import GeneralMultibrot.ActualSuppliedChartCommonCharacteristic
public import GeneralMultibrot.ActualSatelliteOlderMarkExclusion
public import GeneralMultibrot.ActualShiftedCriticalChildFamily
public import GeneralMultibrot.ActualHybridRegularLift

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualRelativeChildChartImages
open GeneralMultibrot.ActualRelativeMarkedChildGeometry GeneralMultibrot.ActualAllResidueParentChart
open GeneralMultibrot.ActualRelativeSectorChart GeneralMultibrot.ActualSuppliedChartCommonCharacteristic
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualSharedChildGapMark
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualHybridRegularLift
noncomputable section
namespace GeneralMultibrot.ActualRawValueModelMark
set_option maxHeartbeats 2600000

/-- Exact power congruence between the reserved raw pair at any
positive old phase and at the relative critical residue. -/
theorem actual_reserved_pair_phase_shift {d p q i:ℕ} (hd:2≤d) (hq:2≤q) (hi:i<p)
    {c y:ℂ} (hc:c∈RepellingInfinite d) (hPer:ExactPeriodicPoint d c y p)
    {A B H H':ℝ} (hA:A∈landingAngles d hd c y) (hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^(q*p))=phaseAngle A) (hBP:(phaseAngle B)^(d^(q*p))=phaseAngle B)
    {C W C' W':Set ℂ}
    (M:MarkedStrip hd c (q*p-i) y A B H C W)
    (M':MarkedStrip hd c (q*p-(p-1)) y A B H' C' W')
    {r r':Fin d} (hr:M.x r=(criticalIter d c)^[i] y)
    (hr':M'.x r'=(criticalIter d c)^[p-1] y) :
    ((phaseAngle (M.L r))^(d^(p-i-1))=phaseAngle (M'.L r')∧
      (phaseAngle (M.R r))^(d^(p-i-1))=phaseAngle (M'.R r'))∨
    ((phaseAngle (M.L r))^(d^(p-i-1))=phaseAngle (M'.R r')∧
      (phaseAngle (M.R r))^(d^(p-i-1))=phaseAngle (M'.L r')) := by
  have hN:p≤q*p:=by simpa using Nat.mul_le_mul_right p (show 1≤q by omega)
  have hReg(j:ℕ):cycleMultiplier d c ((criticalIter d c)^[j] y) (q*p-j)≠0:=by
    have hj:ExactPeriodicPoint d c ((criticalIter d c)^[j] y) p:=exact_periodic_shift hPer j
    apply regular_fiber_of_no_critical_orbit hd (m:=q*p-j) (b:=((criticalIter d c)^[q*p-j] (((criticalIter d c)^[j] y)))) _ rfl
    intro k hk
    have hPer':PeriodicPointOfPeriod d c ((criticalIter d c)^[q*p-j] (((criticalIter d c)^[j] y))) p:=
      hj.periodic.iterate _
    exact critical_orbit_cannot_meet_preperiodic hc (m:=0) hPer.1
      (by simpa only [orbitPoint,iterate_zero,id_eq] using hPer'.2) k
  have hM:=actual_reserved_raw_pair_shifted_global hd (hi.le.trans hN) hc.1 hA hB hAP hBP M hr (hReg i)
  have hM':=actual_reserved_raw_pair_shifted_global hd ((Nat.sub_le p 1).trans hN) hc.1 hA hB hAP hBP M' hr' (hReg (p-1))
  have hShift(T:ℝ): (phaseAngle ((d:ℝ)^i*T))^(d^(p-i-1))=phaseAngle ((d:ℝ)^(p-1)*T):=by
    rw [show (d:ℝ)^i=((d^i:ℕ):ℝ) by simp,show (d:ℝ)^(p-1)=((d^(p-1):ℕ):ℝ) by simp,
      phaseAngle_pow,phaseAngle_pow,←pow_mul,←pow_add,show i+(p-i-1)=p-1 by omega]
  rcases hM with ⟨hL,hR⟩|⟨hL,hR⟩ <;> rcases hM' with ⟨hL',hR'⟩|⟨hL',hR'⟩
  · exact Or.inl ⟨by rw [hL,hShift,hL'],by rw [hR,hShift,hR']⟩
  · exact Or.inr ⟨by rw [hL,hShift,hR'],by rw [hR,hShift,hL']⟩
  · exact Or.inr ⟨by rw [hL,hShift,hR'],by rw [hR,hShift,hL']⟩
  · exact Or.inl ⟨by rw [hL,hShift,hL'],by rw [hR,hShift,hR']⟩

/-- Actual normalized critical-value pair at the relative critical
residue. No extra critical-vs-noncritical labels or intrinsic divider
hypothesis are imposed. The old critical-value and opposite return
witnesses are proved from actual complete child gap assignment. -/
theorem actual_raw_critical_residue_model_mark {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c a y:ℂ} (hc:c∈RepellingInfinite d) (ha:a∈multibrotSet d) (hPer:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (hOldU:Lold.U=connectedComponentIn (((criticalIter d c)^[p]) ⁻¹' Lold.V) 0)
    (hOldVc:IsPreconnected Lold.V) (hOldVb:Bornology.IsBounded Lold.V)
    (hOld0:(0:ℂ)∈littleFill Lold)
    (hNewU:Lnew.U=connectedComponentIn (((criticalIter d c)^[p*q]) ⁻¹' Lnew.V) 0)
    (hNewVc:IsPreconnected Lnew.V) (hNewVb:Bornology.IsBounded Lnew.V) (hNewVf:IsPreconnected Lnew.Vᶜ)
    (hNewSkip:∀z∈Lnew.U,∀k:ℕ,0<k→k<p*q→(criticalIter d c)^[k] z≠0)
    (hNew0:(0:ℂ)∈littleFill Lnew)
    (hSub:littleFill Lnew⊆littleFill Lold)
    (hy:y∈criticalIter d c '' littleFill Lnew)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJ0:J 0=0)
    (hJc:ContinuousOn J Lold.V) (hJi:InjOn J Lold.V)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆Lold.V→IsOpen (J '' W))
    (hVo:IsOpen V0) (hKV:littleFill Lold⊆V0) (hVU:V0⊆Lold.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J '' littleFill Lold=filledJuliaSet d a)
    {A B H:ℝ} (hA:A∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    {W:Set ℂ}
    (M:MarkedStrip hd c (q*p-(p-1)) y A B H ((criticalIter d c)^[p] '' littleFill Lnew) W)
    {r:Fin d} (hr:M.x r=(criticalIter d c)^[p-1] y) :
    let b:=(criticalIter d c)^[p-1] y
    ∃P Q:ℝ,NextGap (landingAngles d hd a (J b)) P Q∧Q<P+1∧
      a∈gapSector hd a (J b) P Q∧1<‖cycleMultiplier d a (J b) 1‖∧
      (phaseAngle P)^(d^q)=phaseAngle P∧(∀k:ℕ,0<k→(phaseAngle P)^(d^k)=phaseAngle P→q≤k)∧
      ((Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,M.L r)))) (𝓝[>] 0) (𝓝 (phaseAngle P))∧
        Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,M.R r)))) (𝓝[>] 0) (𝓝 (phaseAngle Q)))∨
       (Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,M.L r)))) (𝓝[>] 0) (𝓝 (phaseAngle Q))∧
        Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,M.R r)))) (𝓝[>] 0) (𝓝 (phaseAngle P))))∧
      J '' (littleFill Lold∩inside hd c b (M.L r) (M.R r))=filledJuliaSet d a∩inside hd a (J b) P Q := by
  dsimp only
  let f:=criticalIter d c
  let b:=f^[p-1] y
  let K:=littleFill Lold
  let ι0:Fin q:=⟨0,by omega⟩
  let ι1:Fin q:=⟨q-1,by omega⟩
  let C:=fun j:Fin q=>f^[j.val*p+(p-1)+1] '' littleFill Lnew
  have hp:0<p:=hPer.1
  have hP:ExactPeriodicPoint d c b p:=exact_periodic_shift hPer (p-1)
  have hRep:1<‖cycleMultiplier d c b p‖:=hc.2.1 _ _ hP.periodic
  have hyRep:1<‖cycleMultiplier d c y p‖:=hc.2.1 _ _ hPer.periodic
  have hAway:∀k:ℕ,criticalOrbit d c k≠b:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hp
    (by simpa only [orbitPoint,iterate_zero,id_eq] using hP.periodic.2)
  have hAwayF(j:ℕ):(f^[p])^[j] 0≠b:=by rw [←iterate_mul];exact hAway _
  obtain ⟨hC,⟨L,R,hGap,hInj,hCov,hSide⟩,hApproach⟩:=
    actual_relative_marked_children_geometry (i:=p-1) hd hq (by omega) hc hPer Lold Lnew
      hOldU hOldVc hOldVb hOld0 hNewU hNewVc hNewVb hNewVf hNewSkip hNew0 hSub hy hA hAP hAM
  have hC0:C ι0=f^[p] '' littleFill Lnew:=by
    change f^[0*p+(p-1)+1] '' littleFill Lnew=_
    rw [show 0*p+(p-1)+1=p by omega]
  have hC1:C ι1=f^[p*q] '' littleFill Lnew:=by
    change f^[(q-1)*p+(p-1)+1] '' littleFill Lnew=_
    rw [Nat.sub_mul,one_mul,Nat.mul_comm q p,show p*q-p+(p-1)+1=p*q by
      have hpq:p≤p*q:=by simpa using Nat.mul_le_mul_left p (show 1≤q by omega)
      omega]
  have hbK:b∈K:=by
    have e:(f^[p-1+1]) '' littleFill Lold=K:=by rw [show p-1+1=p by omega];exact actual_return_image_little_fill hd Lold hOldU hOldVc hOldVb hOld0
    exact e ▸ ((hC ι0).1 (hC ι0).2.1)
  have hG:NextGap (landingAngles d hd c b) (M.L r) (M.R r):=by
    dsimp [b] at hr ⊢
    rw [←hr];exact (M.pair_gap r).1
  have hG1:M.R r<M.L r+1:=(M.pair_gap r).2
  have ⟨hAP',hAM'⟩:=actual_orbit_angle_exact_period hd hc.1 hPer
    (norm_ne_zero_iff.1 ((zero_lt_one.trans hyRep).ne')) (Nat.mul_pos hp (by omega)) hA hAP hAM (p-1) hG.1
  have hCrit:f^[p] 0∈gapSector hd c b (M.L r) (M.R r):=by
    have e:f^[p] 0∈(f^[p] '' littleFill Lnew)\{M.x r}:=⟨mem_image_of_mem _ hNew0,by rw [hr];exact hAway p⟩
    change f^[p] 0∈inside hd c ((criticalIter d c)^[p-1] y) (M.L r) (M.R r)
    rw [←hr];exact M.puncture_inward r e
  have hCne:((f^[p] '' littleFill Lnew)\{b}).Nonempty:=by
    rw [←hC0];exact (hC ι0).2.2.2.2
  have hPhase:=actual_reserved_strip_gap_is_assigned_child hd hc.1 M hr hCne
    (hGap ι0).1 (hGap ι0).2 (by rw [←hC0];exact hSide ι0)
  have hNe:phaseAngle (M.L r)≠phaseAngle (L ι1):=by
    rw [hPhase.1]
    intro he
    have e:=hInj he
    have e':0=q-1:=congrArg Fin.val e
    omega
  have hOpp: (f^[p])^[q] 0∈gapSector hd c b (M.R r) (M.L r+1):=by
    have hSide':(f^[p])^[q] 0∈inside hd c b (L ι1) (R ι1):=by
      apply hSide ι1
      change (f^[p])^[q] 0∈C ι1\{b}
      rw [hC1,←iterate_mul];exact ⟨mem_image_of_mem _ hNew0,hAway _⟩
    rw [opposite_sector_eq]
    exact other_adjacent_gap_in_opposite_side hd hc.1 hG hG1 (hGap ι1).1 (hGap ι1).2 hNe hSide'
  obtain ⟨T,P,Q,hBij,hCard,hTF,hPQ,hQ1,hEnds,hChart,haS,hRepM,hPper,hPmin,_,_⟩:=
    actual_supplied_chart_common_characteristic hd hp hq hc.1 ha Lold hOld0 hbK hP hRep
      hJ0 hJc hJi hOpen hImg hVo hKV hVU hConj hG hG1 hAP' hAM' hCrit hOpp hAwayF
  have hLim (X:ℝ) (hX:X∈landingAngles d hd c b):
      Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,X)))) (𝓝[>] 0) (𝓝 (T (phaseAngle X))):=by
    simp only [physicalStrip_eq_angle_ray];exact (hTF _ ⟨norm_phaseAngle X,hX⟩).2
  refine ⟨P,Q,hPQ,hQ1,haS,hRepM,hPper,hPmin,?_,hChart⟩
  rcases hEnds with h|h
  · exact Or.inl ⟨h.1 ▸ hLim _ hG.1,h.2 ▸ hLim _ hG.2.1⟩
  · exact Or.inr ⟨h.1 ▸ hLim _ hG.1,h.2 ▸ hLim _ hG.2.1⟩

end GeneralMultibrot.ActualRawValueModelMark
