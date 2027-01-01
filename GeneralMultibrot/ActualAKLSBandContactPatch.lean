/- A physical touching phase contributes one compact quotient trace.
Its calibrated QC fragment gives the actual comparison germ
on every sufficiently small punctured phase point after sewing,
with no dependence on a branch chosen on the disconnected trace. -/
module
public import GeneralMultibrot.ActualAKLSContactGapLog
public import GeneralMultibrot.ActualAKLSPhaseShellExpansion
public import GeneralMultibrot.ActualAKLSPhysicalDescendedMatches

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.ActualAKLSPhysicalAccessContour
open GeneralMultibrot.ActualAKLSContactGapAssignment GeneralMultibrot.ActualAKLSContactQuotientGeometry
open GeneralMultibrot.ActualAKLSContactGapLog GeneralMultibrot.ActualAKLSPhysicalPhaseQuotient
open GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualSectorSimplyConnected GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualAKLSPhaseTrace GeneralMultibrot.ActualAKLSPhaseShellExpansion
open GeneralMultibrot.ActualAKLSPhysicalDescendedMatches GeneralMultibrot.ActualAKLSForwardMultiplierQuotient
open GeneralMultibrot.ActualAKLSReverseMultiplierQuotient GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualAKLSBandContactPatch
set_option maxHeartbeats 5000000

variable {d:ℕ}{hd:2≤d}{a b x y:ℂ}{n q:ℕ}
  {Ca:ContactCoordinate d hd a x n}{Cb:ContactCoordinate d hd b y n}

structure BandInput (Da:ContactFan Ca q)(Db:ContactFan Cb q)(i:Fin q) where
  K : Set ℂ
  K' : Set ℂ
  H : ℂ→ℂ
  βH : NoWanderingDomains.BeltramiCoeff
  hK : IsCompact K
  hKsub : K⊆filledJuliaSet d a
  hK'sub : K'⊆filledJuliaSet d b
  hx : x∈K
  hy : y∈K'
  hKc : IsPreconnected (K\{x})
  hKn : (K\{x}).Nonempty
  hK'c : IsPreconnected K'
  hK'n : (K'\{y}).Nonempty
  hInv : MapsTo ((criticalIter d a)^[n]) K K
  hH : NoWanderingDomains.IsQCAnalytic H βH
  hHy : H x=y
  hHK : H '' K=K'
  hConj : ∀ᶠ z in 𝓝 x,(criticalIter d b)^[n] (H z)=H ((criticalIter d a)^[n] z)
  hGa : NextGap (landingAngles d hd a x) (Da.R i.val).angle (Da.R (i.val+1)).angle
  hGb : NextGap (landingAngles d hd b y) (Db.R i.val).angle (Db.R (i.val+1)).angle
  ha1 : (Da.R (i.val+1)).angle<(Da.R i.val).angle+1
  hb1 : (Db.R (i.val+1)).angle<(Db.R i.val).angle+1
  hKa : K\{x}⊆gapSector hd a x (Da.R i.val).angle (Da.R (i.val+1)).angle
  hKb : K'\{y}⊆gapSector hd b y (Db.R i.val).angle (Db.R (i.val+1)).angle

structure QuotientPatch (Da:ContactFan Ca q)(Db:ContactFan Cb q)(i:Fin q) where
  W : Set ℂ
  Q : ℂ→ℂ
  LL : ℂ→ℂ
  βQ : NoWanderingDomains.BeltramiCoeff
  hW : IsCompact W
  hQ : NoWanderingDomains.IsQCAnalytic Q βQ
  hQ0 : Q 0=0
  hLLc : Continuous LL
  hLLE : ∀z,exp (LL z)=Q (exp z)
  hWA : W⊆band Da.F i.val
  hWB : Q '' W⊆band Db.F i.val

structure BandPatch {Da:ContactFan Ca q}{Db:ContactFan Cb q}{i:Fin q}
    (I:BandInput Da Db i) extends QuotientPatch Da Db i where
  recover :
    ∀ H N:ℂ→ℂ,
    (∀w,H (exp Ca.v*w)=exp Cb.v*H w)→
    (∀z,H (exp z)=exp ((Cb.v/angularDeck)*N (angularDeck*z/Ca.v)))→
    ∀ O:Set ℂ,IsOpen O→W⊆O→(∀z,exp z∈O→N z=LL z)→
    ∃δ>0,∀z∈(I.K\{x})∩ball x δ,
      (fun w=>Cb.ψ.symm (H (Ca.ψ w)))=ᶠ[𝓝 z]I.H

theorem actual_physical_band_patch (Da:ContactFan Ca q)(Db:ContactFan Cb q)
    (hn:0<n)(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hCa:NoWanderingDomains.IsQCAnalytic Ca.ψ βa)
    (hCb:NoWanderingDomains.IsQCAnalytic Cb.ψ βb)
    (i:Fin q)(I:BandInput Da Db i):
    Nonempty (BandPatch I):=by
  obtain ⟨La,hLa,hLaE,δa,hδa,_,hAcal⟩:=actual_calibrated_gap_log Da hn ha (I.hKsub I.hx) I.hGa I.ha1 i.isLt rfl
  obtain ⟨Lb,hLb,hLbE,δb,hδb,_,hBcal⟩:=actual_calibrated_gap_log Db hn hb (I.hK'sub I.hy) I.hGb I.hb1 i.isLt rfl
  have hHS:MapsTo I.H (I.K\{x}) (I.K'\{y}):=by
    intro z hz
    exact ⟨I.hHK ▸ mem_image_of_mem _ hz.1,fun he=>hz.2 (I.hH.1.1.injective (he.trans I.hHy.symm))⟩
  obtain ⟨G,bG,hG,hG0,hGhom,E,hEc,hEE,hEang,hEdyn,r,hR,hGloc,hEL,Q,bQ,hQ,hQ0,hQE⟩:=
    actual_physical_phase_quotient hn ha hb Ca Cb hCa hCb (Da.R 0) (Db.R 0)
      I.hKsub I.hK'sub I.hx I.hy I.hKc I.hKn I.hK'c I.hK'n I.hH I.hHy I.hHK I.hConj
      (hLa.mono I.hKa) (hLb.mono I.hKb)
      (fun z hz=>hLaE z (I.hKa hz)) (fun z hz=>hLbE z (I.hKb hz))
  have hχ0:Ca.ψ.symm 0=x:=by rw [←Ca.ψ0,Ca.ψ.symm_apply_apply]
  have hNearA:∀ᶠ w in 𝓝 (0:ℂ),Ca.ψ.symm w∈ball x δa:=by
    apply Ca.ψ.symm.continuous.continuousAt.preimage_mem_nhds
    simp only [hχ0];exact ball_mem_nhds x hδa
  have hNearB:∀ᶠ w in 𝓝 (0:ℂ),I.H (Ca.ψ.symm w)∈ball y δb:=by
    have hC:Continuous (I.H∘Ca.ψ.symm):=I.hH.1.1.continuous.comp Ca.ψ.symm.continuous
    apply hC.continuousAt.preimage_mem_nhds
    change ball y δb∈𝓝 (I.H (Ca.ψ.symm 0));rw [hχ0,I.hHy];exact ball_mem_nhds y hδb
  obtain ⟨s,hs,hNear⟩:=Metric.mem_nhds_iff.1 (hNearA.and hNearB)
  let ρ:=min (min s r) Ca.r/2
  have hρ:0<ρ:=div_pos (lt_min (lt_min hs hR) Ca.rpos) (by norm_num)
  have hρs:ρ<s:=by dsimp [ρ];linarith [min_le_left (min s r) Ca.r,min_le_left s r]
  have hρr:ρ<r:=by dsimp [ρ];linarith [min_le_left (min s r) Ca.r,min_le_right s r]
  have hρC:ρ<Ca.r:=by dsimp [ρ];linarith [min_le_right (min s r) Ca.r,Ca.rpos]
  have hAL(z:ℂ)(hz:z∈I.K\{x})(hw:‖Ca.ψ z‖≤ρ):quotient Ca.v (La z)∈band Da.F i.val:=by
    have h:=hNear (mem_ball_zero_iff.2 (hw.trans_lt hρs))
    change Ca.ψ.symm (Ca.ψ z)∈ball x δa∧I.H (Ca.ψ.symm (Ca.ψ z))∈ball y δb at h
    rw [Ca.ψ.symm_apply_apply] at h
    exact (hAcal z ⟨I.hKa hz,h.1⟩).2
  have hBL(z:ℂ)(hz:z∈I.K\{x})(hw:‖Ca.ψ z‖≤ρ):quotient Cb.v (Lb (I.H z))∈band Db.F i.val:=by
    have h:=hNear (mem_ball_zero_iff.2 (hw.trans_lt hρs))
    change Ca.ψ.symm (Ca.ψ z)∈ball x δa∧I.H (Ca.ψ.symm (Ca.ψ z))∈ball y δb at h
    rw [Ca.ψ.symm_apply_apply] at h
    exact (hBcal _ ⟨I.hKb (hHS hz),h.2⟩).2
  have hEL'(z:ℂ)(hz:z∈I.K\{x})(hw:‖Ca.ψ z‖≤ρ):E (La z)=Lb (I.H z):=hEL z hz (hw.trans_lt hρr)
  let S:=physicalShell Ca.ψ Ca.v I.K ρ
  let W:=quotientTrace Ca.v S (closedFundamental Da)
  obtain ⟨hW,hWA,hWB,hCover⟩:=actual_phase_trace Da Db i.isLt I.hK hρ hHS
    (fun z hz=>hLaE z (I.hKa hz)) hAL hBL hEL' hQE
  have hu:Ca.v≠0:=fun he=>by have h:=Ca.vpos;rw [he,zero_re] at h;exact (lt_irrefl _ h)
  have hv:Cb.v≠0:=fun he=>by have h:=Cb.vpos;rw [he,zero_re] at h;exact (lt_irrefl _ h)
  have hLLc:Continuous (quotientLift Ca.v Cb.v E):=by unfold quotientLift;fun_prop
  refine ⟨{ W:=W,Q:=Q,LL:=quotientLift Ca.v Cb.v E,βQ:=bQ,
            hW:=hW,hQ:=hQ,hQ0:=hQ0,hLLc:=hLLc,hLLE:=hQE,hWA:=hWA,hWB:=hWB,
            recover:=?_ }⟩
  intro F N hFhom hFE O hO hWO hN
  have hSmall:∀ᶠ z in 𝓝 x,‖Ca.ψ z‖<ρ:=by
    have hC:Continuous (fun z=>‖Ca.ψ z‖):=continuous_norm.comp Ca.ψ.continuous
    exact hC.continuousAt.eventually (Iio_mem_nhds (by change ‖Ca.ψ x‖<ρ;rw [Ca.ψ0,norm_zero];exact hρ))
  obtain ⟨δ,hδ,hδmem⟩:=Metric.mem_nhds_iff.1 hSmall
  refine ⟨δ,hδ,?_⟩
  rintro z ⟨hz,hzδ⟩
  have hw:Ca.ψ z∈Ca.ψ '' I.K:=mem_image_of_mem _ hz.1
  have hw0:Ca.ψ z≠0:=fun he=>hz.2 (Ca.ψ.injective (he.trans Ca.ψ0.symm))
  have hwR:‖Ca.ψ z‖<ρ:=hδmem hzδ
  obtain ⟨k,hk,_⟩:=actual_phase_expand_preserves Ca I.hInv hρ hρC hw hw0 hwR.le
  obtain ⟨z',hz',he⟩:=hk.1
  have hz'x:z'≠x:=fun hz'x=>mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) hw0 (by rw [←he,hz'x,Ca.ψ0])
  have hz'S:Ca.ψ z'∈S:=he.symm ▸ hk
  have hTr:quotient Ca.v (La z')∈W:=hCover z' ⟨hz',hz'x⟩ hz'S
  have hgerm:F=ᶠ[𝓝 ((exp Ca.v)^k*Ca.ψ z)]G:=actual_reverse_quotient_local_match hu hv
    hFE hEE hO hN ((hLaE z' (I.hKa ⟨hz',hz'x⟩)).trans he) (hWO hTr)
  have hgerm':F=ᶠ[𝓝 (Ca.ψ z)]G:=actual_homothetic_germ_backshift (exp_ne_zero _) (exp_ne_zero _) hFhom hGhom k hgerm
  have hBall:ball (0:ℂ) r∈𝓝 (Ca.ψ z):=isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hwR.trans hρr))
  have hLoc:∀ᶠ w in 𝓝 (Ca.ψ z),G w=Cb.ψ (I.H (Ca.ψ.symm w)):=
    Filter.eventually_of_mem hBall (fun w hw=>hGloc _ hw)
  have hFG:F=ᶠ[𝓝 (Ca.ψ z)](fun w=>Cb.ψ (I.H (Ca.ψ.symm w))):=hgerm'.trans hLoc
  have hC:Tendsto Ca.ψ (𝓝 z) (𝓝 (Ca.ψ z)):=Ca.ψ.continuous.continuousAt.tendsto
  filter_upwards [hFG.comp_tendsto hC] with w hw
  change Cb.ψ.symm (F (Ca.ψ w))=I.H w
  change F (Ca.ψ w)=Cb.ψ (I.H (Ca.ψ.symm (Ca.ψ w))) at hw
  rw [hw,Ca.ψ.symm_apply_apply,Cb.ψ.symm_apply_apply]

end GeneralMultibrot.ActualAKLSBandContactPatch
