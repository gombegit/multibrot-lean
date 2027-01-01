/- Narrower exact input for idempotence: candidate hybrid conjugacy
is required ONLY on the literal output domain, never on larger X.
Exact idempotence for an independently constructed lower-band
projector applied to an already genuine marked same-label upper
projector output. The smaller physical inverse solves the actual
input return, and its global external map is holomorphic above
the exact first-exit support. Marked comparison pulls inward to
the literal fill and removes the finite normalized root. No
abstract same-slice retraction assumed. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveSameLabelSequentialUniqueness
public import GeneralMultibrot.ActualPrimitiveTwoBandExactCutoffs
public import GeneralMultibrot.ActualPrimitiveCommonMarkedCapRoom
public import GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
public import GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveSameLabelSequentialUniqueness
open GeneralMultibrot.ActualPrimitiveTanGermIdentity
open GeneralMultibrot.ActualPrimitiveTwoBandExactCutoffs
open GeneralMultibrot.ActualPrimitiveCommonMarkedCapRoom
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveIdempotenceOnlyOutputConjugacy
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_fixed_label_idempotence_from_output_conjugacy
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {a' a b c e E:ℝ}(ha':0<a')(haa:a'<a)(ha:a<c/(d:ℝ))
    (hbc:b<c)(hce:c/(d:ℝ)<e)(heE:e<E)(heb:e<b)
    {X:Set ℂ}(hWX:{z:ℂ|matedGreen d y H z<E}⊆X)
    {q:ℕ→Tan d X}{q₀:Tan d X}
    (hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {M:ℕ→ℂ→ℂ}{Φ J₀ J₁ L:ℕ→ℂ≃ₜℂ}
    {βΦ κ₀ κ₁:ℕ→BeltramiCoeff}
    (hΦQ:∀j,IsQCAnalytic (Φ j) (βΦ j))
    (hJQ₀:∀j,IsQCAnalytic (J₀ j) (κ₀ j))
    (hJQ₁:∀j,IsQCAnalytic (J₁ j) (κ₁ j))
    (hJ00:∀j,J₀ j 0=0)(hJ10:∀j,J₁ j 0=0)
    (hHy₀:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J₀ j) z)
    (hHy₁:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (J₁ j) z)
    (hJ₀:∀z,Joint (fun j=>⇑(J₀ j)) H z)
    (hJ₁I:∀z,Joint (fun j=>⇑(J₁ j).symm) H.symm z)
    (hJ₁:∀z,Joint (fun j=>⇑(J₁ j)) H z)
    (hΦJ:∀z,Joint (fun j=>⇑(Φ j)) id z)
    {χ:ℂ→ℝ}
    (hMatch:∀j z,matedGreen d y H z∈Icc a' c→fn (q j) (M j z)=fn q₀ z)
    (hΦ:∀j z,Φ j z=z+χ z •(M j z-z))
    (hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (hL:∀j z,L j (J₀ j z)=Φ j (H z))
    (hLhol:∀j,DifferentiableOn ℂ (L j) (J₀ j '' {z:ℂ|c/(d:ℝ)<greenPotential d y z})):
    let W:={z:ℂ|matedGreen d y H z<E}
    ∀{g:ℕ→Tan d W},
      (∀j z,J₀ j z∈W→fn (g j) (J₀ j z)=J₀ j (criticalIter d y z))→
      (∀j z,J₁ j z∈W→fn (q j) (J₁ j z)=J₁ j (criticalIter d y z))→
      ∀ᶠ j in atTop,g j=tanRestrict hWX (q j):=by
  dsimp only
  let W:={z:ℂ|matedGreen d y H z<E}
  intro g hConj₀ hConj₁
  let f:ℕ→Tan d W:=fun j=>tanRestrict hWX (q j)
  have hd0:0<(d:ℝ):=by positivity
  have hc:0<c:=(div_pos_iff_of_pos_right hd0).1 ((ha'.trans haa).trans ha)
  have he:0<e:=(div_pos hc hd0).trans hce
  obtain ⟨r,a₀,ell,t,u,b₀,S,s,l,v,hr,hra,haell,hellt,htu,hub,hbS,hPow,huPow,huE,
      hcs,hsl,hlv,hve,hsell,hLell,hVu,hcl⟩:=
    actual_two_band_exact_cutoffs hd hc he (by simpa[mul_comm] using (div_lt_iff₀ hd0).1 hce)
  obtain ⟨hWo,hWs,hWb,hWc,hWcl,hW0⟩:=actual_mated_open_cap hd hy H (he.trans heE)
  have hConn:IsPreconnected W:=hWs.isPathConnected.isConnected.isPreconnected
  let Ψ:ℕ→ℂ≃ₜℂ:=fun j=>H.trans (Φ j)
  have hΨQ:∀j,∃β:BeltramiCoeff,IsQCAnalytic (Ψ j) β:=fun j=>qc_comp (f:=Φ j) (g:=H) (hΦQ j) hH
  choose γ hγ using hΨQ
  have hΨ0:∀j,Ψ j 0=0:=by
    intro j
    have hτ0:matedGreen d y H (H 0)=0:=by simp[matedGreen,greenPotential_zero_of_mem hd hy]
    change Φ j (H 0)=0
    rw[hΦ,hLow _ (hτ0.symm ▸ ha'.le),zero_smul,add_zero,hH0]
  have hΨJ:∀z,Joint (fun j=>⇑(Ψ j)) H z:=by
    intro z
    have hfst : Tendsto (@Prod.fst ℕ ℂ) (atTop ×ˢ 𝓝 z) atTop := tendsto_fst
    have hsnd : Tendsto (@Prod.snd ℕ ℂ) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
    have he := (hΦJ (H z)).at hfst ((H.continuous.tendsto z).comp hsnd)
    exact he
  have hHol:∀j,DifferentiableOn ℂ (L j) (J₀ j '' {z:ℂ|z∉filledJuliaSet d y∧ell<‖globalPhi d hd y z‖}):=by
    intro j
    apply (hLhol j).mono
    apply image_mono
    intro z hz
    have hDom:(y,z)∈dynamicalDomain d:=by
      change greenPotential d y 0<greenPotential d y z
      rw[greenPotential_zero_of_mem hd hy]
      exact greenPotential_pos_of_not_mem_filled hd hz.1
    have hNorm:‖globalPhi d hd y z‖=Real.exp (greenPotential d y z):=
      (globalChart d hd).phi_norm (y,z) hDom
    exact hcs.trans (Real.exp_lt_exp.mp (hsell.trans (hz.2.trans_eq hNorm)))
  have hΦCap:∀ᶠ j in atTop,∀z,greenPotential d y z≤e→Φ j (H z)∈W:=
    actual_common_marked_cap_room hd (y:=y) hΨJ heE
  have hCap₀:∀ᶠ j in atTop,∀z,Real.exp (greenPotential d y z)<Real.exp e→J₀ j z∈W:=by
    filter_upwards[actual_common_marked_cap_room hd (y:=y) hJ₀ heE] with j hj z hz
    exact hj z (Real.exp_lt_exp.mp hz).le
  have hCap₁:∀ᶠ j in atTop,∀z,Real.exp (greenPotential d y z)<Real.exp e→J₁ j z∈W:=by
    filter_upwards[actual_common_marked_cap_room hd (y:=y) hJ₁ heE] with j hj z hz
    exact hj z (Real.exp_lt_exp.mp hz).le
  have hConj₁':∀j z,J₁ j z∈W→fn (f j) (J₁ j z)=J₁ j (criticalIter d y z):=by
    intro j z hz
    rw[fn_tanRestrict_eq hWX _ (subset_closure hz),hConj₁ j z hz]
  have hMatchEv:∀ᶠ j in atTop,∀z,l<greenPotential d y z→ greenPotential d y z<v→
      fn (f j) (Φ j (H z))=Φ j (H (criticalIter d y z)):=by
    filter_upwards[hΦCap] with j hj z hzL hzV
    have hzW:Φ j (H z)∈W:=hj z (hzV.trans hve).le
    have hzBase:H z∈X:=hWX (by
      change greenPotential d y (H.symm (H z))<E
      rw[H.symm_apply_apply]
      exact hzV.trans (hve.trans heE))
    have hzPlateau:matedGreen d y H (H z)∈Icc a b:=by
      change greenPotential d y (H.symm (H z))∈Icc a b
      rw[H.symm_apply_apply]
      exact ⟨(ha.trans (hcs.trans (hsl.trans hzL))).le,(hzV.trans (hve.trans heb)).le⟩
    have hzBand:matedGreen d y H (H z)∈Icc a' c:=⟨haa.le.trans hzPlateau.1,hzPlateau.2.trans hbc.le⟩
    have hφeq:Φ j (H z)=M j (H z):=by rw[hΦ,hPlateau _ hzPlateau,one_smul];ring
    have hzImage:c<matedGreen d y H (H (criticalIter d y z)):=by
      change c<greenPotential d y (H.symm (H (criticalIter d y z)))
      rw[H.symm_apply_apply,greenPotential_step d hd]
      exact hcl.trans (mul_lt_mul_of_pos_left hzL hd0)
    rw[fn_tanRestrict_eq hWX _ (subset_closure hzW),hφeq,hMatch j _ hzBand,hBase hzBase,
      hΦ,hHigh _ hzImage.le,zero_smul,add_zero]
    simp[conjugateIter]
  have hComp:∀ᶠ j in atTop,∀w,ell<‖w‖→‖w‖<u→
    L j (fn (g j) (J₀ j (globalChi d hd y w)))=
      fn (f j) (L j (J₀ j (globalChi d hd y w))):=by
    filter_upwards[hMatchEv,hCap₀] with j hj hc₀
    intro w hwL hwU
    have hRound:(y,w)∈dynamicalRound d:=by
      change Real.exp (greenPotential d y 0)<‖w‖
      rw[greenPotential_zero_of_mem hd hy,Real.exp_zero]
      exact hr.trans (hra.trans (haell.trans hwL))
    let z:=globalChi d hd y w
    have hDom:(y,z)∈dynamicalDomain d:=(globalChart d hd).chi_maps (y,w) hRound
    have hNorm:Real.exp (greenPotential d y z)=‖w‖:=by
      have hN:‖globalPhi d hd y z‖=Real.exp (greenPotential d y z):=
        (globalChart d hd).phi_norm (y,z) hDom
      rw[(globalChart d hd).phi_chi (y,w) hRound] at hN
      exact hN.symm
    have hzL:l<greenPotential d y z:=Real.exp_lt_exp.mp (hLell.trans_lt (hwL.trans_eq hNorm.symm))
    have hzV:greenPotential d y z<v:=Real.exp_lt_exp.mp ((hNorm.trans_lt hwU).trans_eq hVu.symm)
    change L j (fn (g j) (J₀ j z))=fn (f j) (L j (J₀ j z))
    rw[hConj₀ j z (hc₀ z (hNorm.trans_lt (hwU.trans huE))),hL,hL]
    exact (hj z hzL hzV).symm
  have hAll:=hCap₀.and (hCap₁.and hComp)
  obtain ⟨N,hN⟩:=eventually_atTop.1 hAll
  let σ:ℕ→ℕ:=fun n=>n+N
  have hσ:Tendsto σ atTop atTop:=tendsto_add_atTop_nat N
  have hNN(j:ℕ):N≤σ j:=by dsimp[σ];omega
  have reindex {A:ℕ→ℂ→ℂ}{B:ℂ→ℂ}(hJ:∀z,Joint A B z):
      ∀z,Joint (fun j=>A (σ j)) B z:=fun z=>(hJ z).at (hσ.comp tendsto_fst) tendsto_snd
  have hTail:=actual_same_label_sequential_germ hd hy
    (fun j=>hJQ₀ (σ j)) (fun j=>hJQ₁ (σ j)) (fun j=>hγ (σ j))
    (fun j=>hJ00 (σ j)) (fun j=>hJ10 (σ j)) (fun j=>hΨ0 (σ j)) hH0
    (fun j=>hHy₀ (σ j)) (fun j=>hHy₁ (σ j))
    (reindex hΨJ) (reindex hJ₀) (reindex hJ₁I)
    (fun j=>fn_nrm (by omega) hWo (hH0 ▸ hW0) (g (σ j)))
    (fun j=>fn_nrm (by omega) hWo (hH0 ▸ hW0) (f (σ j)))
    (fun _=>hWo) (fun _=>hWo) (fun j=>(fn_diff (g (σ j))).1) (fun j=>(fn_diff (f (σ j))).1)
    (fun j=>hConj₀ (σ j)) (fun j=>hConj₁' (σ j))
    hr hra (haell.trans hellt) (htu.trans hub) hbS haell hellt htu hub hPow huPow
    huE huE (fun j=>(hN _ (hNN j)).1) (fun j=>(hN _ (hNN j)).2.1)
    (fun j=>hHol (σ j)) (fun j z _ _=>hL (σ j) z) (fun j=>(hN _ (hNN j)).2.2)
  obtain ⟨n,hn⟩:=eventually_atTop.1 hTail
  apply eventually_atTop.2
  refine ⟨n+N,?_⟩
  intro j hj
  have heq:σ (j-N)=j:=by dsimp[σ];omega
  have hnj:n≤j-N:=by omega
  have hEq:=hn (j-N) hnj
  rw[heq] at hEq
  exact actual_tan_eq_of_germ hWo hConn (hH0 ▸ hW0) hEq
end GeneralMultibrot.ActualPrimitiveIdempotenceOnlyOutputConjugacy
