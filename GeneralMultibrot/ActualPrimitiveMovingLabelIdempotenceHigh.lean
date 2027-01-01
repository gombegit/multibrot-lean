/- Moving-label idempotence with the actual old physical matching
family and same transferred outer map. The raw limits of both
hybrid charts may differ on the limiting filled interiors. Both
physical core images, their exterior agreement, and the true
cutoff comparison suffice. No assertion of full corrected hybrid
convergence and no fixed-class inclusion are extra hypotheses. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingLabelGermFromCutoffHigh
public import GeneralMultibrot.ActualPrimitiveMovingLabelAnnulusMatch
public import GeneralMultibrot.ActualPrimitiveVaryingLabelCorrectedCap
public import GeneralMultibrot.ActualPrimitiveMovingTwoBandCutoffs
public import GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
public import GeneralMultibrot.ActualPrimitiveTanGermIdentity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveMovingLabelGermFromCutoffHigh
open GeneralMultibrot.ActualPrimitiveMovingLabelAnnulusMatch
open GeneralMultibrot.ActualPrimitiveVaryingLabelCorrectedCap
open GeneralMultibrot.ActualPrimitiveMovingTwoBandCutoffs
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveTanGermIdentity
open GeneralMultibrot.ActualPrimitiveCommonMarkedCapRoom
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
namespace GeneralMultibrot.ActualPrimitiveMovingLabelIdempotenceHigh
set_option autoImplicit false
set_option maxHeartbeats 550000

theorem actual_moving_label_idempotence_high
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {labels:ℕ→ℂ}(hLabels:∀j,labels j∈multibrotSet d)
    (hLim:Tendsto labels atTop (𝓝 y))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {a' a b c e E:ℝ}(ha':0<a')(haa:a'<a)(ha:a<c/(d:ℝ))
    (hbc:b<c)(hce:c/(d:ℝ)<e)(heE:e<E)(heb:e<b)
    {X:Set ℂ}(hWX:{z:ℂ|matedGreen d y H z<E}⊆X)
    {q:ℕ→Tan d X}{q₀:Tan d X}
    (hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {M:ℕ→ℂ→ℂ}{Φ J₀ J₁:ℕ→ℂ≃ₜℂ}{L:ℕ→ℂ→ℂ}
    {βΦ κ₀ κ₁:ℕ→BeltramiCoeff}
    (hΦQ:∀j,IsQCAnalytic (Φ j) (βΦ j))
    (hJQ₀:∀j,IsQCAnalytic (J₀ j) (κ₀ j))
    (hJQ₁:∀j,IsQCAnalytic (J₁ j) (κ₁ j))
    (hJ00:∀j,J₀ j 0=0)(hJ10:∀j,J₁ j 0=0)
    (hHy₀:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (J₀ j) z)
    (hHy₁:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (J₁ j) z)
    {R₀ R₁:ℂ≃ₜℂ}
    (hJ₀:∀z,Joint (fun j=>⇑(J₀ j)) R₀ z)
    (hJ₁:∀z,Joint (fun j=>⇑(J₁ j)) R₁ z)
    (hJ₁I:∀z,Joint (fun j=>⇑(J₁ j).symm) R₁.symm z)
    (hFill₀:R₀ '' filledJuliaSet d y=H '' filledJuliaSet d y)
    (hFill₁:R₁ '' filledJuliaSet d y=H '' filledJuliaSet d y)
    (hExt₀:∀z∉filledJuliaSet d y,R₀ z=H z)
    (hExt₁:∀z∉filledJuliaSet d y,R₁ z=H z)
    (hΦJ:∀z,Joint (fun j=>⇑(Φ j)) id z)
    {χ:ℂ→ℝ}
    (hMatch:∀j z,matedGreen d y H z∈Icc a' c→fn (q j) (M j z)=fn q₀ z)
    (hΦ:∀j z,Φ j z=z+χ z •(M j z-z))
    (hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (hL:∀j z,c/(d:ℝ)<greenPotential d (labels j) z→
      L j (J₀ j z)=Φ j (H (ActualPrimitiveExteriorMating.cross d hd (labels j) y z)))
    (hLhol:∀j,DifferentiableOn ℂ (L j)
      (J₀ j '' {z:ℂ|c/(d:ℝ)<greenPotential d (labels j) z})):
    let W:={z:ℂ|matedGreen d y H z<E}
    ∀{g:ℕ→Tan d W},
      (∀j z,J₀ j z∈W→fn (g j) (J₀ j z)=J₀ j (criticalIter d (labels j) z))→
      (∀j z,J₁ j z∈W→fn (q j) (J₁ j z)=J₁ j (criticalIter d (labels j) z))→
      ∀ᶠ j in atTop,g j=tanRestrict hWX (q j)∧
        (∀z,c/(d:ℝ)<greenPotential d (labels j) z→L j (J₀ j z)=J₀ j z)∧
        ∀z∈filledJuliaSet d (labels j),J₀ j z=J₁ j z:=by
  dsimp only
  let W:={z:ℂ|matedGreen d y H z<E}
  intro g hConj₀ hConj₁
  let f:ℕ→Tan d W:=fun j=>tanRestrict hWX (q j)
  have hd0:0<(d:ℝ):=by positivity
  have hc:0<c:=(div_pos_iff_of_pos_right hd0).1 ((ha'.trans haa).trans ha)
  have he:0<e:=(div_pos hc hd0).trans hce
  obtain ⟨r,a₀,ell,t,u,b₀,S,s,l,v,hr,hra,haell,hellt,htu,hub,hbS,hPow,huPow,huE,
    hcs,hsl,hlv,hve,hsa,hsell,hLell,hVu,hcl⟩:=
    actual_moving_two_band_cutoffs hd hc he (by simpa[mul_comm] using (div_lt_iff₀ hd0).1 hce)
  obtain ⟨hWo,hWs,hWb,hWc,hWcl,hW0⟩:=actual_mated_open_cap hd hy H (he.trans heE)
  have hConn:IsPreconnected W:=hWs.isPathConnected.isConnected.isPreconnected
  have hWzero:(0:ℂ)∈W:=hH0 ▸ hW0
  let Ψ:ℕ→ℂ≃ₜℂ:=fun j=>H.trans (Φ j)
  have hΨJ:∀z,Joint (fun j=>⇑(Ψ j)) H z:=by
    intro z
    exact (hΦJ (H z)).at tendsto_fst (H.continuous.continuousAt.tendsto.comp tendsto_snd)
  have hΦ0(j:ℕ):Φ j 0=0:=by
    have hτ0:matedGreen d y H (H 0)=0:=by simp[matedGreen,greenPotential_zero_of_mem hd hy]
    rw[←hH0,hΦ,hLow _ (show matedGreen d y H (H 0) ≤ a' by rw [hτ0];exact ha'.le),zero_smul,add_zero]
  have hJ₀Ext:∀z∉filledJuliaSet d y,Joint (fun j=>⇑(J₀ j)) H z:=by
    intro z hz
    unfold Joint
    rw[←hExt₀ z hz]
    exact hJ₀ z
  have hJ₁ExtI:∀z∉filledJuliaSet d y,Joint (fun j=>⇑(J₁ j).symm) H.symm (H z):=by
    intro z hz
    unfold Joint
    rw[H.symm_apply_apply,←hExt₁ z hz]
    have h:=hJ₁I (R₁ z)
    unfold Joint at h
    rwa[R₁.symm_apply_apply] at h
  have hΦCap:∀ᶠ j in atTop,∀z,greenPotential d y z≤e→Φ j (H z)∈W:=
    actual_common_marked_cap_room hd (y:=y) hΨJ heE
  have hCap₀':∀ᶠ j in atTop,∀z,greenPotential d (labels j) z≤e→J₀ j z∈W:=
    actual_varying_corrected_cap_room hd hLabels hLim hJ₀ hFill₀ hExt₀ heE
  have hCap₁':∀ᶠ j in atTop,∀z,greenPotential d (labels j) z≤e→J₁ j z∈W:=
    actual_varying_corrected_cap_room hd hLabels hLim hJ₁ hFill₁ hExt₁ heE
  have hCap₀:∀ᶠ j in atTop,∀z,Real.exp (greenPotential d (labels j) z)<Real.exp e→J₀ j z∈W:=by
    filter_upwards[hCap₀'] with j hj z hz
    exact hj z (Real.exp_lt_exp.mp hz).le
  have hCap₁:∀ᶠ j in atTop,∀z,Real.exp (greenPotential d (labels j) z)<Real.exp e→J₁ j z∈W:=by
    filter_upwards[hCap₁'] with j hj z hz
    exact hj z (Real.exp_lt_exp.mp hz).le
  have hConj₁':∀j z,J₁ j z∈W→fn (f j) (J₁ j z)=J₁ j (criticalIter d (labels j) z):=by
    intro j z hz
    rw[fn_tanRestrict_eq hWX _ (subset_closure hz),hConj₁ j z hz]
  have hs:0<c/(d:ℝ):=div_pos hc hd0
  have hsl':c/(d:ℝ)<l:=hcs.trans hsl
  have hal:a<l:=ha.trans hsl'
  have hvb:v<b:=hve.trans heb
  have hCompHeight:∀ᶠ j in atTop,∀z,l<greenPotential d (labels j) z→
      greenPotential d (labels j) z<v→
        L j (fn (g j) (J₀ j z))=fn (f j) (L j (J₀ j z)):=by
    filter_upwards[hΦCap,hCap₀'] with j hjΦ hjCap
    have hMatch':∀z,matedGreen d y H z∈Ioo l v→fn (f j) (M j z)=fn q₀ z:=by
      intro z hz
      have hPlat:matedGreen d y H z∈Icc a b:=⟨(hal.trans hz.1).le,(hz.2.trans hvb).le⟩
      have hM:Φ j z=M j z:=by rw[hΦ,hPlateau _ hPlat,one_smul];ring
      have hWz:M j z∈W:=by
        rw[←hM,←H.apply_symm_apply z]
        apply hjΦ
        exact (hz.2.trans hve).le
      rw[fn_tanRestrict_eq hWX _ (subset_closure hWz)]
      exact hMatch j z ⟨(haa.trans_le hPlat.1).le,hPlat.2.trans hbc.le⟩
    have hBase':∀z,matedGreen d y H z∈Ioo l v→fn q₀ z=conjugateIter d y H z:=by
      intro z hz
      exact hBase (hWX ((hz.2.trans hve).trans heE))
    exact actual_moving_label_annulus_match hd hy (hLabels j) hs hsl' hlv hal hvb hcl
      hMatch' hBase' (hΦ j) hPlateau hHigh (hL j) (hConj₀ j)
      (fun z hz=>hjCap z (hz.trans hve).le)
  have hComp:∀ᶠ j in atTop,∀w,ell<‖w‖→‖w‖<u→
    L j (fn (g j) (J₀ j (globalChi d hd (labels j) w)))=
       fn (f j) (L j (J₀ j (globalChi d hd (labels j) w))):=by
    filter_upwards[hCompHeight] with j hj w hwL hwU
    have hRound:(labels j,w)∈dynamicalRound d:=by
      change Real.exp (greenPotential d (labels j) 0)<‖w‖
      rw[greenPotential_zero_of_mem hd (hLabels j),Real.exp_zero]
      exact hr.trans (hra.trans (haell.trans hwL))
    let z:=globalChi d hd (labels j) w
    have hDom:(labels j,z)∈dynamicalDomain d:=(globalChart d hd).chi_maps (labels j,w) hRound
    have hNorm:Real.exp (greenPotential d (labels j) z)=‖w‖:=by
      have hN:‖globalPhi d hd (labels j) z‖=Real.exp (greenPotential d (labels j) z):=
        (globalChart d hd).phi_norm (labels j,z) hDom
      rw[show globalPhi d hd (labels j) z=w from (globalChart d hd).phi_chi (labels j,w) hRound] at hN
      exact hN.symm
    have hzL:l<greenPotential d (labels j) z:=Real.exp_lt_exp.mp (hLell.trans_lt (hwL.trans_eq hNorm.symm))
    have hzV:greenPotential d (labels j) z<v:=Real.exp_lt_exp.mp ((hNorm.trans_lt hwU).trans_eq hVu.symm)
    exact hj z hzL hzV
  have hGerm:=actual_moving_label_germ_from_cutoff_high hd hy hLabels hLim hH hH0
    hJQ₀ hJQ₁ hΦQ hJ00 hJ10 hΦ0 hΦJ hJ₁ExtI hJ₀Ext hHy₀ hHy₁
    (fun j=>fn_nrm (by omega) hWo hWzero (g j))
    (fun j=>fn_nrm (by omega) hWo hWzero (f j))
    (fun _=>hWo) (fun _=>hWo) (fun j=>(fn_diff (g j)).1) (fun j=>(fn_diff (f j)).1)
    hConj₀ hConj₁' hr hra (haell.trans hellt) (htu.trans hub) hbS haell hellt htu hub
    hPow huPow hs hsa huE huE hCap₀ hCap₁ hLhol hL hComp
  filter_upwards[hGerm] with j hj
  exact ⟨actual_tan_eq_of_germ hWo hConn hWzero hj.1,hj.2⟩

end GeneralMultibrot.ActualPrimitiveMovingLabelIdempotenceHigh
