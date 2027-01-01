/-
Private general-degree Multibrot. The actual reserved value-child pair
at every old residue has exactly the same normalized characteristic
model sector, with genuine two-sided filled approach and exact
open chart, not a separate sector selected at each residue.
-/
module
public import GeneralMultibrot.ActualRawValueModelMark

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualRelativeChildChartImages
open GeneralMultibrot.ActualRelativeMarkedChildGeometry GeneralMultibrot.ActualAllResidueParentChart
open GeneralMultibrot.ActualRelativeSectorChart GeneralMultibrot.ActualRawValueModelMark
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualSharedChildGapMark
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualHybridRegularLift
open GeneralMultibrot.ActualShortestPortraitSector
noncomputable section
namespace GeneralMultibrot.ActualRelativeRawChartGeometry
set_option maxHeartbeats 2400000

theorem actual_relative_raw_value_chart_geometry {d p q i:ℕ} (hd:2≤d) (hq:2≤q) (hi:i<p)
    {c a y:ℂ} (hc:c∈RepellingInfinite d) (ha:a∈multibrotSet d) (hPer:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (hOldU:Lold.U=connectedComponentIn (((criticalIter d c)^[p]) ⁻¹' Lold.V) 0)
    (hOldVc:IsPreconnected Lold.V) (hOldVb:Bornology.IsBounded Lold.V)
    (hOldVf:IsPreconnected Lold.Vᶜ)
    (hOldSkip:∀z∈Lold.U,∀k:ℕ,0<k→k<p→(criticalIter d c)^[k] z≠0)
    (hOld0:(0:ℂ)∈littleFill Lold)
    (hNewU:Lnew.U=connectedComponentIn (((criticalIter d c)^[p*q]) ⁻¹' Lnew.V) 0)
    (hNewVc:IsPreconnected Lnew.V) (hNewVb:Bornology.IsBounded Lnew.V)
    (hNewVf:IsPreconnected Lnew.Vᶜ)
    (hNewSkip:∀z∈Lnew.U,∀k:ℕ,0<k→k<p*q→(criticalIter d c)^[k] z≠0)
    (hNew0:(0:ℂ)∈littleFill Lnew) (hSub:littleFill Lnew⊆littleFill Lold)
    (hy:y∈criticalIter d c '' littleFill Lnew)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJ0:J 0=0)
    (hJc:ContinuousOn J Lold.V) (hJi:InjOn J Lold.V)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆Lold.V→IsOpen (J '' W))
    (hVo:IsOpen V0) (hKV:littleFill Lold⊆V0) (hVU:V0⊆Lold.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J '' littleFill Lold=filledJuliaSet d a)
    {A B H H':ℝ} (hA:A∈landingAngles d hd c y) (hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(p*q))=phaseAngle B)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    {W W':Set ℂ}
    (M:MarkedStrip hd c (q*p-i) y A B H ((criticalIter d c)^[i+1] '' littleFill Lnew) W)
    (M':MarkedStrip hd c (q*p-(p-1)) y A B H' ((criticalIter d c)^[p] '' littleFill Lnew) W')
    {r r':Fin d} (hr:M.x r=(criticalIter d c)^[i] y)
    (hr':M'.x r'=(criticalIter d c)^[p-1] y)
    {P Q:ℝ} (hPQ:NextGap (landingAngles d hd a (J ((criticalIter d c)^[p-1] y))) P Q)
    (hQ1:Q<P+1) (haS:a∈inside hd a (J ((criticalIter d c)^[p-1] y)) P Q)
    (hEnds:
      (Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,M'.L r')))) (𝓝[>] 0) (𝓝 (phaseAngle P))∧
        Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,M'.R r')))) (𝓝[>] 0) (𝓝 (phaseAngle Q)))∨
      (Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,M'.L r')))) (𝓝[>] 0) (𝓝 (phaseAngle Q))∧
        Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,M'.R r')))) (𝓝[>] 0) (𝓝 (phaseAngle P)))) :
    let F:=(criticalIter d c)^[p]
    let G:=(criticalIter d c)^[p-i-1]
    let K:=(criticalIter d c)^[i+1] '' littleFill Lold
    let J':=J∘G
    let b:=(criticalIter d c)^[i] y
    let C0:=(criticalIter d c)^[i+1] '' littleFill Lnew
    J' b=J ((criticalIter d c)^[p-1] y)∧J' b≠a∧
    C0⊆K∧b∈C0∧NextGap (landingAngles d hd c b) (M.L r) (M.R r)∧
    b∈closure (K∩inside hd c b (M.L r) (M.R r)) ∧ b∈closure (K∩outside hd c b (M.L r) (M.R r))∧
    ((Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,M.L r)))) (𝓝[>] 0) (𝓝 (phaseAngle P))∧
      Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,M.R r)))) (𝓝[>] 0) (𝓝 (phaseAngle Q)))∨
     (Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,M.L r)))) (𝓝[>] 0) (𝓝 (phaseAngle Q))∧
      Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,M.R r)))) (𝓝[>] 0) (𝓝 (phaseAngle P))))∧
    J' '' (K∩inside hd c b (M.L r) (M.R r))=filledJuliaSet d a∩inside hd a (J' b) P Q∧
    (∃ V V':Set ℂ,G '' K=littleFill Lold ∧ IsCompact K ∧ K⊆filledJuliaSet d c∧
      IsOpen V ∧ IsOpen V' ∧ K⊆V' ∧ V'⊆V ∧
      ContinuousOn J' V∧InjOn J' V∧(∀W:Set ℂ,IsOpen W→W⊆V→IsOpen (J' '' W))∧
      J' '' K=filledJuliaSet d a∧(∀z∈V',J' (F z)=criticalIter d a (J' z))∧
      (∀z∈K,∀ᶠ w in 𝓝 z,F w∈K→w∈K)) := by
  dsimp only
  let f:=criticalIter d c
  let F:=f^[p]
  let G:=f^[p-i-1]
  let K:=f^[i+1] '' littleFill Lold
  let J':=J∘G
  let b:=f^[i] y
  let C0:=f^[i+1] '' littleFill Lnew
  have hp:0<p:=hPer.1
  have hC0K:C0⊆K:=image_mono hSub
  have hbC0:b∈C0:=by obtain ⟨z,hz,rfl⟩:=hy;exact ⟨z,hz,by rw [iterate_succ_apply]⟩
  have hbK:=hC0K hbC0
  have hG:NextGap (landingAngles d hd c b) (M.L r) (M.R r):=by
    change NextGap (landingAngles d hd c ((criticalIter d c)^[i] y)) _ _
    rw [←hr];exact (M.pair_gap r).1
  have hGap1: M.R r<M.L r+1:=(M.pair_gap r).2
  have hGb:J' b=J (f^[p-1] y):=by
    change J (f^[p-i-1] (f^[i] y))=_
    rw [←iterate_add_apply,show p-i-1+i=p-1 by omega]
  obtain ⟨hC,_,hApproach⟩:=actual_relative_marked_children_geometry (i:=i) hd hq hi hc hPer Lold Lnew
    hOldU hOldVc hOldVb hOld0 hNewU hNewVc hNewVb hNewVf hNewSkip hNew0 hSub hy hA hAP hAM
  have hApproach':b∈closure (K∩inside hd c b (M.L r) (M.R r))∧b∈closure (K∩outside hd c b (M.L r) (M.R r)):=
    hApproach _ _ hG hGap1
  have hPerB:ExactPeriodicPoint d c b p:=exact_periodic_shift hPer i
  have hNo:∀k:ℕ,criticalOrbit d c k≠b:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hp
    (by simpa only [orbitPoint,iterate_zero,id_eq] using hPerB.periodic.2)
  have hPhase:=actual_reserved_pair_phase_shift hd hq hi hc hPer hA hB
    (by simpa only [Nat.mul_comm q p] using hAP) (by simpa only [Nat.mul_comm q p] using hBP) M M' hr hr'
  have hShiftEnds:
      (Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,M.L r)))) (𝓝[>] 0) (𝓝 (phaseAngle P))∧
       Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,M.R r)))) (𝓝[>] 0) (𝓝 (phaseAngle Q)))∨
      (Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,M.L r)))) (𝓝[>] 0) (𝓝 (phaseAngle Q))∧
       Tendsto (fun t=>globalPhi d hd a (J' (physicalStrip hd c (t,M.R r)))) (𝓝[>] 0) (𝓝 (phaseAngle P))):=by
    rcases hPhase with ⟨hL,hR⟩|⟨hL,hR⟩ <;> rcases hEnds with ⟨hP',hQ'⟩|⟨hP',hQ'⟩
    · exact Or.inl ⟨actual_shifted_phase_limit_of_power_eq hd hc.1 J hL hP',
        actual_shifted_phase_limit_of_power_eq hd hc.1 J hR hQ'⟩
    · exact Or.inr ⟨actual_shifted_phase_limit_of_power_eq hd hc.1 J hL hP',
        actual_shifted_phase_limit_of_power_eq hd hc.1 J hR hQ'⟩
    · exact Or.inr ⟨actual_shifted_phase_limit_of_power_eq hd hc.1 J hL hQ',
        actual_shifted_phase_limit_of_power_eq hd hc.1 J hR hP'⟩
    · exact Or.inl ⟨actual_shifted_phase_limit_of_power_eq hd hc.1 J hL hQ',
        actual_shifted_phase_limit_of_power_eq hd hc.1 J hR hP'⟩
  obtain ⟨V,V',hGK,hKcomp,hKG,hV,hV',hKV',hV'V,hJ'c,hJ'i,hJ'o,hJ'img,hJ'Conj,hBack⟩:=
    actual_parent_chart_every_residue hd hp hi Lold hOldU hOldVc hOldVb hOldVf hOldSkip hOld0
      hJc hJi hOpen hVo hKV hVU hConj hImg
  have hKsub:K⊆V:=hKV'.trans hV'V
  have hCrit: f^[i+1] 0∈K∩inside hd c b (M.L r) (M.R r):=by
    have e:f^[i+1] 0∈C0:=mem_image_of_mem _ hNew0
    refine ⟨hC0K e,?_⟩
    change f^[i+1] 0∈inside hd c ((criticalIter d c)^[i] y) (M.L r) (M.R r)
    rw [←hr]
    exact M.puncture_inward r ⟨e,by rw [hr];exact hNo _⟩
  have hCritImg:J' (f^[i+1] 0)=a:=by
    change J (f^[p-i-1] (f^[i+1] 0))=a
    rw [←iterate_add_apply,show p-i-1+(i+1)=p by omega,hConj _ (hKV hOld0),hJ0]
    change (0:ℂ)^d+a=a
    rw [zero_pow (by omega),zero_add]
  have hNe:J' b≠a:=fun he=>hNo (i+1) ((hJ'i (hKsub hbK) (hKsub hCrit.1) (he.trans hCritImg.symm)).symm)
  have hPQ':NextGap (landingAngles d hd a (J' b)) P Q:=by rw [hGb];exact hPQ
  have haS':a∈inside hd a (J' b) P Q:=by rw [hGb];exact haS
  have hNe1:(K∩inside hd c b (M.L r) (M.R r)).Nonempty:=Set.Nonempty.of_closure ⟨b,hApproach'.1⟩
  have hNe2:(K∩outside hd c b (M.L r) (M.R r)).Nonempty:=Set.Nonempty.of_closure ⟨b,hApproach'.2⟩
  have hChart:=actual_selected_sector_correspondence hd hc.1 ha hG.2.2.1 hGap1 hPQ'.2.2.1 hQ1 hG.1 hG.2.1
    hKcomp hbK hKG hV hKsub hJ'c hJ'i hJ'o hJ'img hPQ'.1 hPQ'.2.1 hShiftEnds ⟨hNe1,hNe2⟩ hCrit (hCritImg.symm ▸ haS')
  exact ⟨hGb,hNe,hC0K,hbC0,hG,hApproach'.1,hApproach'.2,hShiftEnds,hChart.1,
    ⟨V,V',hGK,hKcomp,hKG,hV,hV',hKV',hV'V,hJ'c,hJ'i,hJ'o,hJ'img,hJ'Conj,hBack⟩⟩

end GeneralMultibrot.ActualRelativeRawChartGeometry
