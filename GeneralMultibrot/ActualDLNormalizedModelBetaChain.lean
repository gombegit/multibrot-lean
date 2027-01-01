/-
Actual normalized degree-d β-side chain for a true satellite little
return. The compact branch and contacts are derived from actual
portrait sectors and the exact entire critical preimage, not binary
extreme pairing.
-/
module
public import GeneralMultibrot.ActualDLBetaChainMarks
public import GeneralMultibrot.ActualDLCompactInverseChain
public import GeneralMultibrot.ActualFixedPointsCriticalGap
public import GeneralMultibrot.ActualRawPhaseCapture
public import GeneralMultibrot.ActualArbitraryChildPhaseNoncut
public import GeneralMultibrot.ActualFixedSatelliteSurvivors
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLBetaInverseSector GeneralMultibrot.ActualDLCompactInverseChain
open GeneralMultibrot.ActualFixedPointsCriticalGap GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.ActualArbitraryChildPhaseNoncut
open GeneralMultibrot.ActualFixedSatelliteSurvivors GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualInverseFanSectorIncidence
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.CutTopology
namespace GeneralMultibrot.ActualDLNormalizedModelBetaChain
open GeneralMultibrot.ActualDLBetaChainMarks GeneralMultibrot.ActualDLBetaAngularWindow GeneralMultibrot.ActualDLBetaWindowTower
set_option maxHeartbeats 2500000

/-- Actual β-normalized backward petals of a satellite of a
unicritical model, with exact consecutive contacts and return
images. This theorem has no arbitrary Markov graph premise. -/
theorem actual_normalized_model_beta_chain {d q:ℕ}(hd:2≤d)(hq:2≤q){c a b:ℂ}
    (hc:c∈multibrotSet d)(ha:criticalIter d c a=a)(hRep:1<‖cycleMultiplier d c a 1‖)
    (hb:criticalIter d c b=b)(hba:b≠a)
    (hb0:(0:ℝ)∈landingAngles d hd c b)(hReg:∀r:ℕ,(criticalIter d c)^[r] c≠a)
    {A B:ℝ}(hG:NextGap (landingAngles d hd c a) A B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    (L:LittleReturn d c q)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[q]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀k:ℕ,0 < k→k<q→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    (ha1:a∈criticalIter d c ''littleFill L)
    (hcS:c∈inside hd c a A B)
    (hCl:criticalIter d c ''littleFill L⊆closure (inside hd c a A B)):
    ∃ (C D P Q:ℝ)(x:ℂ)(H:ℂ→ℂ),
      NextGap (landingAngles d hd c a) C D ∧ D<C+1 ∧ 1/(d:ℝ)<D-C ∧ (phaseAngle C)^d=phaseAngle A ∧
      C<0∧0<D∧P=C/d∧Q=D/d∧
      (0:ℂ)∈inside hd c a C D ∧ b∈inside hd c a C D ∧
      criticalIter d c x=a∧x≠a∧x∈littleFill L∧
      P<Q∧Q<P+1∧Q-P=(D-C)/(d:ℝ)∧
      P∈landingAngles d hd c x∧Q∈landingAngles d hd c x∧
      b∈inside hd c x P Q ∧ inside hd c x P Q⊆inside hd c a C D∧
      (let T:=closure (inside hd c a C D)∩filledJuliaSet d c
       let U:=closure (inside hd c x P Q)∩filledJuliaSet d c
       let R:ℕ→Set ℂ:=fun t=>H^[t] ''littleFill L
       littleFill L⊆T∧U⊆T∧a∉U∧littleFill L∩U={x}∧ContinuousOn H T∧BijOn H T U∧H a=x∧
       (∀z∈T,criticalIter d c (H z)=z)∧
       (∀t,IsCompact (R t)∧IsConnected (R t))∧
       (∀t,R t∩R (t+1)={H^[t] x})∧
       (∀ t u : ℕ, (u ≥ t+2) → Disjoint (R t) (R u))∧
       (∀t,criticalIter d c '' R (t+1)=R t)∧
       (∀t,0<t→R t⊆U)):=by
  let f:=criticalIter d c
  let K:=littleFill L
  let S:=inside hd c a A B
  obtain ⟨α,β,hCrit0,hD0,hαβ,hBig0,hLen,hβ0,hα0,hZero0,_,_,_⟩:=
    actual_fixed_portrait_sector_diagram hd hc ha hRep hG hB1 hcS
  have hD1':α+1<β+1:=by linarith
  have hbW0:b∈inside hd c a β (α+1):=(actual_other_fixed_point_in_critical_gap hd hq hc ha hRep hb hba hG hB1 hcS hAP hAM
    hCrit0 hD1' hBig0 hβ0).1
  obtain ⟨j,hC0,hD0',hCrit,hD1,hShift⟩:=actual_beta_gap_normalization hd hc hba.symm hb0 hCrit0 hD1' hbW0
  let C:ℝ:=β+(j:ℝ)
  let D:ℝ:=α+1+(j:ℝ)
  let W:=inside hd c a C D
  have hBig:1/(d:ℝ)<D-C:=by dsimp[C,D];linarith
  have hβ:(phaseAngle C)^d=phaseAngle A:=by dsimp[C];rw[phaseAngle_add_int,hβ0]
  have hCrit0':(0:ℂ)∈W:=by change (0:ℂ)∈inside hd c a (β+(j:ℝ)) (α+1+(j:ℝ));rw[hShift];exact hZero0
  have hbW:b∈W:=by change b∈inside hd c a (β+(j:ℝ)) (α+1+(j:ℝ));rw[hShift];exact hbW0
  have hCN:phaseAngle A≠phaseAngle C:=by
    intro he
    have hz:(phaseAngle A)^(d^1)=phaseAngle A:=by rw[pow_one,he];exact hβ.trans he
    exact (not_le_of_gt (by omega:1<q)) (hAM 1 one_pos hz)
  have hComp:=other_adjacent_gap_in_opposite_side hd hc hG hB1 hCrit hD1 hCN
  have hOpp:outside hd c a A B=(closure S)ᶜ:=
    (show inside hd c a B (A+1)=outside hd c a A B from opposite_sector_eq hd c a A B).symm.trans
      (opposite_sector_compl_closure hd hc hG.2.2.1 hB1 hG.1 hG.2.1)
  have hWcl:W⊆(closure S)ᶜ:=by rw[←hOpp];exact hComp
  have hcW:c∉W:=fun h=>hWcl h (subset_closure hcS)
  have hac:a≠c:=fun h=>hReg 0 (by simpa using h.symm)
  obtain ⟨x,hxa,hxb,hP,hQ,hbX,hBij⟩:=actual_zero_normalized_inverse_sector hd hc hb hba.symm hac hb0 hC0 hD0' hD1
    hCrit.1 hCrit.2.1 hbW hcW
  let P:ℝ:=C/d
  let Q:ℝ:=D/d
  have hPQlen:Q-P=(D-C)/(d:ℝ):=by dsimp[P,Q];ring
  have hdR:0<(d:ℝ):=by positivity
  have hPQ:P<Q:=(div_lt_div_iff_of_pos_right hdR).2 hCrit.2.2.1
  have hQ1:Q<P+1:=by
    have hd2:(2:ℝ)≤d:=by exact_mod_cast hd
    have h:(D-C)/(d:ℝ)<1:=(div_lt_one hdR).2 (by linarith)
    linarith
  have hxne:x≠a:=by
    intro he
    have hP':P∈landingAngles d hd c a:=he ▸ hP
    have hCneg:C<0:=hC0
    have hCsmall:C<P:=by
      dsimp[P]
      apply (lt_div_iff₀ hdR).2
      have h1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
      nlinarith
    exact hCrit.2.2.2.2 P hP' ⟨hCsmall,(div_neg_of_neg_of_pos hC0 hdR).trans hD0'⟩
  obtain ⟨w,hw,hwB,hwL,hwR,hwβ,hwSub⟩:=actual_iterated_beta_window hd hc ha hb hba.symm hReg hb0 hCrit hC0 hD0' hD1 hbW hcW 1
  have hL':P∈landingAngles d hd c w:=by simpa only[P,pow_one] using hwL
  have he:x=w:=tendsto_nhds_unique hP hL'
  have hXW:inside hd c x P Q⊆W:=by
    rw[he];simpa only[W,P,Q,pow_one] using hwSub
  change f a=a at ha
  change f x=a at hxa
  let T:=closure W∩filledJuliaSet d c
  let V:=inside hd c x P Q
  let U:=closure V∩filledJuliaSet d c
  have hUT:U⊆T:=inter_subset_inter_left _ (closure_mono hXW)
  have hFull:f⁻¹' (f '' K)=K:=actual_first_phase_fill_full_preimage hd (by omega:0<q) L hU h0
  have haK:a∈K:=hFull ▸ (show a∈f⁻¹' (f '' K) from by change f a∈f '' K;rw[ha];exact ha1)
  have hxK:x∈K:=hFull ▸ (show x∈f⁻¹' (f '' K) from by change f x∈f '' K;rw[hxa];exact ha1)
  have hKG:K⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled (by omega:0<q) L
    (mem_littleCycle.2 ⟨0,by omega,z,hz,by simp⟩)
  obtain ⟨hKc,hKcon,hKne,hKpun⟩:=actual_arbitrary_little_phase_noncut hd (by omega:0<q) (i:=0) (by omega:0<q)
    hc L hU hVc hVb hVf hSkip h0 (by simpa only [iterate_zero,image_id] using haK) hG.1 hAP
  have hKp:IsPreconnected (K\{a}):=by simpa only [iterate_zero,image_id] using hKpun
  have hC':Tendsto (fun t=>physicalStrip hd c (t,C)) (𝓝[>] 0) (𝓝 a):=by simp only [physicalStrip_eq_angle_ray];exact hCrit.1
  have hD':Tendsto (fun t=>physicalStrip hd c (t,D)) (𝓝[>] 0) (𝓝 a):=by simp only [physicalStrip_eq_angle_ray];exact hCrit.2.1
  have hLine:=actual_closed_pair_line hd hc hC' hD'
  have haNot:a∉W:=fun h=>connectedComponentIn_subset _ _ h
    (show a∈cut hd c a C D from Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩)
  have h0a:(0:ℂ)≠a:=fun h=>haNot (h ▸ hCrit0')
  have hKcut:K\{a}⊆(cut hd c a C D)ᶜ:=by
    intro z hz hz'
    have he:z∈filledJuliaSet d c∩cut hd c a C D:=⟨hKG hz.1,hz'⟩
    exact hz.2 (hLine.2 ▸ he)
  have hKW:K\{a}⊆W:=by
    rw[show W=connectedComponentIn (cut hd c a C D)ᶜ 0 from connectedComponentIn_eq hCrit0']
    exact hKp.subset_connectedComponentIn ⟨h0,h0a⟩ hKcut
  have hTe:T=(W∩filledJuliaSet d c)∪{a}:=actual_closed_filled_sector hd hc hCrit.2.2.1 hD1 hCrit.1 hCrit.2.1
  have hKT:K⊆T:=by
    intro z hz
    by_cases he:z=a
    · rw[he];exact hTe.symm ▸ Or.inr (mem_singleton _)
    · exact ⟨subset_closure (hKW ⟨hz,he⟩),hKG hz⟩
  have hUe:U=(V∩filledJuliaSet d c)∪{x}:=actual_closed_filled_sector hd hc hPQ hQ1 hP hQ
  have haU:a∉U:=by
    intro h
    rcases hUe ▸ h with h|h
    · exact haNot (hXW h.1)
    · exact hxne (mem_singleton_iff.1 h).symm
  obtain ⟨H,hH,hHU,hHa,hInv,hBack⟩:=actual_closed_filled_inverse_branch hd hc hCrit.2.2.1 hD1
    hCrit.1 hCrit.2.1 hPQ hQ1 hP hQ hxa hBij
  have hInvf:∀z∈T,f (H z)=z:=hInv
  have hQcontact:K∩U={x}:=by
    apply subset_antisymm
    · rintro z ⟨hz,hzU⟩
      have hzS:f z∈closure S:=hCl (mem_image_of_mem _ hz)
      have hzT:f z∈T:=by
        -- use the full inverse's exact range
        obtain ⟨w,hw,he⟩:=hHU.surjOn hzU
        rwa[←he,hInvf w hw]
      have hza:f z=a:=by
        rcases hTe ▸ hzT with h|h
        · exact (hWcl h.1 hzS).elim
        · exact h
      have hBack':H (f z)=z:=hBack z hzU
      exact mem_singleton_iff.2 (by rw[←hBack',hza,hHa])
    · rintro z hz;rw[mem_singleton_iff.1 hz];exact ⟨hxK,hUe.symm ▸ Or.inr (mem_singleton _)⟩
  have hKcon':IsConnected K:=⟨⟨0,h0⟩,by simpa only [iterate_zero,image_id] using hKcon⟩
  have hChain:=actual_nested_inverse_petal_chain (littleFill_isCompact L) hKcon' hKT hUT hH hHU
    haK hxK hxne.symm haU hHa hQcontact
  let R:ℕ→Set ℂ:=fun t=>H^[t] ''K
  have hRT(t:ℕ):R t⊆T:=image_subset_iff.2 (((hHU.mapsTo.mono_right hUT).iterate t).comp hKT)
  have hShift(t:ℕ):R (t+1)=H ''R t:=by change H^[t+1] ''K=_;rw[iterate_succ',image_comp]
  refine ⟨C,D,P,Q,x,H,hCrit,hD1,hBig,hβ,hC0,hD0',rfl,rfl,hCrit0',hbW,hxa,hxne,hxK,hPQ,hQ1,hPQlen,hP,hQ,hbX,hXW,
    hKT,hUT,haU,hQcontact,hH,hHU,hHa,hInv,hChain.1,hChain.2.1,hChain.2.2,?_,?_⟩
  · intro t
    change f '' R (t+1)=R t
    rw[hShift]
    ext z
    constructor
    · rintro ⟨w,⟨v,hv,rfl⟩,rfl⟩
      rwa[hInvf v (hRT t hv)]
    · intro hz
      exact ⟨H z,mem_image_of_mem _ hz,hInvf z (hRT t hz)⟩
  · intro t ht
    change R t⊆U
    rw[show t=(t-1)+1 by omega,hShift]
    exact image_subset_iff.2 (hHU.mapsTo.comp (hRT _))

end GeneralMultibrot.ActualDLNormalizedModelBetaChain
