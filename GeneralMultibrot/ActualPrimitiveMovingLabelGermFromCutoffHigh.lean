/- Literal moving-label normalized germ comparison. Actual candidate
raw QC limits may disagree with the corrected hybrid on changing
filled interiors. The common high cutoff and model exterior cross
coordinates, true cap occupancy, and one marked ray suffice. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingExteriorCutoffComparison
public import GeneralMultibrot.ActualPrimitiveVaryingLabelOuterRoundHighIdentity
public import GeneralMultibrot.ActualPrimitiveHighIdentityExtend
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMovingExteriorCutoffComparison
open GeneralMultibrot.ActualPrimitiveVaryingLabelRoundExterior
open GeneralMultibrot.ActualPrimitiveVaryingLabelOuterRoundHighIdentity
open GeneralMultibrot.ActualPrimitiveHighIdentityExtend
namespace GeneralMultibrot.ActualPrimitiveMovingLabelGermFromCutoffHigh
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem actual_moving_label_germ_from_cutoff_high
    {d:ℕ}(hd:2≤d){y₀:ℂ}(hy₀:y₀∈multibrotSet d)
    {y:ℕ→ℂ}(hy:∀j,y j∈multibrotSet d)(hyLim:Tendsto y atTop (𝓝 y₀))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {H₀ H₁ Φ:ℕ→ℂ≃ₜℂ}{β₀ β₁ βΦ:ℕ→BeltramiCoeff}
    (hH₀:∀j,IsQCAnalytic (H₀ j) (β₀ j))(hH₁:∀j,IsQCAnalytic (H₁ j) (β₁ j))
    (hΦ:∀j,IsQCAnalytic (Φ j) (βΦ j))
    (hH00:∀j,H₀ j 0=0)(hH10:∀j,H₁ j 0=0)(hΦ0:∀j,Φ j 0=0)
    (hΦJ:∀z,Joint (fun j=>⇑(Φ j)) id z)
    (hExtInv:∀z∉filledJuliaSet d y₀,Joint (fun j=>⇑(H₁ j).symm) H.symm (H z))
    (hExt₀:∀z∉filledJuliaSet d y₀,Joint (fun j=>⇑(H₀ j)) H z)
    (hHy₀:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (y j)→DifferentiableAt ℂ (H₀ j) z)
    (hHy₁:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (y j)→DifferentiableAt ℂ (H₁ j) z)
    {f g:ℕ→ℂ→ℂ}(hf:∀j,Nrm d (f j))(hg:∀j,Nrm d (g j))
    {U₀ U₁:ℕ→Set ℂ}(hU₀:∀j,IsOpen (U₀ j))(hU₁:∀j,IsOpen (U₁ j))
    (hfD:∀j,DifferentiableOn ℂ (f j) (U₀ j))(hgD:∀j,DifferentiableOn ℂ (g j) (U₁ j))
    (hConj₀:∀j z,H₀ j z∈U₀ j→f j (H₀ j z)=H₀ j (criticalIter d (y j) z))
    (hConj₁:∀j z,H₁ j z∈U₁ j→ g j (H₁ j z)=H₁ j (criticalIter d (y j) z))
    {r a b R t ℓ u Rcap₀ Rcap₁ s:ℝ}
    (hr:1<r)(hra:r<a)(hat:a<t)(htb:t<b)(hbR:b<R)
    (haℓ:a<ℓ)(hℓt:ℓ<t)(htu:t<u)(huB:u<b)
    (hPowLow:t<ℓ^d)(hPowHigh:u^d≤b)(hs:0<s)(hsa:Real.exp s<a)
    (huCap₀:u<Rcap₀)(huCap₁:u<Rcap₁)
    (hCap₀:∀ᶠ j in atTop,∀z,Real.exp (greenPotential d (y j) z)<Rcap₀→H₀ j z∈U₀ j)
    (hCap₁:∀ᶠ j in atTop,∀z,Real.exp (greenPotential d (y j) z)<Rcap₁→H₁ j z∈U₁ j)
    {L:ℕ→ℂ→ℂ}
    (hLhol:∀j,DifferentiableOn ℂ (L j) (H₀ j '' {z:ℂ|s<greenPotential d (y j) z}))
    (hL:∀j z,s<greenPotential d (y j) z→L j (H₀ j z)=Φ j (H (cross d hd (y j) y₀ z)))
    (hComp:∀ᶠ j in atTop,∀w,ℓ<‖w‖→‖w‖<u→
      L j (f j (H₀ j (globalChi d hd (y j) w)))=
        g j (L j (H₀ j (globalChi d hd (y j) w)))) :
    ∀ᶠ j in atTop,(f j=ᶠ[𝓝 (0:ℂ)]g j)∧
      (∀z,s<greenPotential d (y j) z→L j (H₀ j z)=H₀ j z)∧
      ∀z∈filledJuliaSet d (y j),H₀ j z=H₁ j z:=by
  have hNorm(j:ℕ)(z:ℂ)(hz:z∉filledJuliaSet d (y j)):
      ‖globalPhi d hd (y j) z‖=Real.exp (greenPotential d (y j) z):=
    (globalChart d hd).phi_norm (y j,z) (by
      change greenPotential d (y j) 0<greenPotential d (y j) z
      rw[greenPotential_zero_of_mem hd (hy j)]
      exact greenPotential_pos_of_not_mem_filled hd hz)
  obtain ⟨G,βG,hG,hG0,hGExt,hExt⟩:=
    actual_moving_exterior_cutoff_comparison hd hy₀ hy hH hH0 hΦ hΦ0 hΦJ hExtInv
      hr hra (b:=b)
  have hHigh(j:ℕ)(z:ℂ)(hz:z∉filledJuliaSet d (y j))
      (hFar:a≤‖globalPhi d hd (y j) z‖):L j (H₀ j z)=G j z:=by
    rw[hGExt j z hz hFar,hL]
    exact Real.exp_lt_exp.mp (hsa.trans_le (hFar.trans_eq (hNorm j z hz)))
  obtain ⟨A,βA,hA,hA0,hClose,hFarFormula⟩:=
    actual_varying_label_round_exterior hd hy₀ hy hyLim hH₁ hG hH10 hG0
      hr hra (hat.trans htb).le hExt hHigh
  have hJhol:∀j,DifferentiableOn ℂ (L j)
      (H₀ j '' {z:ℂ|z∉filledJuliaSet d (y j)∧ℓ<‖globalPhi d hd (y j) z‖}):=by
    intro j
    apply (hLhol j).mono
    apply image_mono
    intro z hz
    exact Real.exp_lt_exp.mp ((hsa.trans haℓ).trans (hz.2.trans_eq (hNorm j z hz.1)))
  let w:ℂ:=((ℓ+1:ℝ):ℂ)
  have hℓ:1<ℓ:=hr.trans (hra.trans haℓ)
  have hw:ℓ<‖w‖:=by
    dsimp[w];rw[Complex.norm_real,Real.norm_of_nonneg (by linarith)];linarith
  let x(j:ℕ):ℂ:=globalChi d hd (y j) w
  let x₀:ℂ:=globalChi d hd y₀ w
  have hRound(j:ℕ):(y j,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d (y j) 0)<‖w‖
    rw[greenPotential_zero_of_mem hd (hy j),Real.exp_zero]
    exact hℓ.trans hw
  have hRound₀:(y₀,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d y₀ 0)<‖w‖
    rw[greenPotential_zero_of_mem hd hy₀,Real.exp_zero]
    exact hℓ.trans hw
  have hChiOut:x₀∉filledJuliaSet d y₀:=by
    have hh:x₀∈{z:ℂ|greenPotential d y₀ 0<greenPotential d y₀ z}:=
      (globalChart d hd).chi_maps (y₀,w) hRound₀
    rwa[actual_domain_eq_basin d hd hy₀] at hh
  have hXOut(j:ℕ):x j∉filledJuliaSet d (y j):=by
    have hh:x j∈{z:ℂ|greenPotential d (y j) 0<greenPotential d (y j) z}:=
      (globalChart d hd).chi_maps (y j,w) (hRound j)
    rwa[actual_domain_eq_basin d hd (hy j)] at hh
  have hXPhi(j:ℕ):globalPhi d hd (y j) (x j)=w:=
    (globalChart d hd).phi_chi (y j,w) (hRound j)
  have hOpen:IsOpen (dynamicalRound d):=by
    unfold dynamicalRound
    exact isOpen_lt ((continuous_greenPotential d hd).comp (continuous_fst.prodMk continuous_const)).rexp continuous_snd.norm
  have hXLim:Tendsto x atTop (𝓝 x₀):=
    ((globalChart d hd).chi_cont.continuousAt (hOpen.mem_nhds hRound₀)).tendsto.comp
      (hyLim.prodMk_nhds tendsto_const_nhds)
  have hDeno:Tendsto (fun j=>H₀ j (x j)) atTop (𝓝 (H x₀)):=
    (hExt₀ _ hChiOut).at tendsto_id hXLim
  have hCross(j:ℕ):cross d hd (y j) y₀ (x j)=x₀:=by
    unfold cross
    rw[hXPhi]
  have hXHigh(j:ℕ):s<greenPotential d (y j) (x j):=by
    apply Real.exp_lt_exp.mp
    rw[←hNorm j _ (hXOut j),hXPhi]
    exact hsa.trans (haℓ.trans hw)
  have hNume:Tendsto (fun j=>L j (H₀ j (x j))) atTop (𝓝 (H x₀)):=by
    have hP: Tendsto (fun j=>Φ j (H x₀)) atTop (𝓝 (H x₀)):=(hΦJ _).pt
    apply hP.congr
    intro j
    rw[hL j _ (hXHigh j),hCross]
  have hxNZ:x₀≠0:=fun he=>hChiOut (he.symm ▸ (mem_multibrotSet_iff_zero_mem_filled d y₀).1 hy₀)
  have hMarkNZ:H x₀≠0:=fun he=>hxNZ (H.injective (he.trans hH0.symm))
  have hMark:Tendsto (fun j=>L j (H₀ j (x j))/H₀ j (x j)) atTop (𝓝 1):=by
    have ht:=hNume.div hDeno hMarkNZ
    rw [div_self hMarkNZ] at ht
    exact ht
  have hAll:=hCap₀.and (hCap₁.and hComp)
  obtain ⟨N,hN⟩:=eventually_atTop.1 hAll
  let σ:ℕ→ℕ:=fun j=>j+N
  have hσ:Tendsto σ atTop atTop:=tendsto_add_atTop_nat N
  have hNN(j:ℕ):N≤σ j:=by dsimp[σ];omega
  have hTail:=actual_varying_label_normalized_germ_high_from_outer_round hd
    (fun j=>hy (σ j)) (fun j=>hH₀ (σ j)) (fun j=>hH₁ (σ j)) (fun j=>hA (σ j))
    (fun j=>hH00 (σ j)) (fun j=>hH10 (σ j)) (fun j=>hA0 (σ j))
    (fun j=>hHy₀ (σ j)) (fun j=>hHy₁ (σ j))
    (fun j=>hf (σ j)) (fun j=>hg (σ j)) (fun j=>hU₀ (σ j)) (fun j=>hU₁ (σ j))
    (fun j=>hfD (σ j)) (fun j=>hgD (σ j)) (fun j=>hConj₀ (σ j)) (fun j=>hConj₁ (σ j))
    hr hra hat htb hbR haℓ hℓt htu huB hPowLow hPowHigh huCap₀ huCap₁
    (fun j=>(hN _ (hNN j)).1) (fun j=>(hN _ (hNN j)).2.1)
    (fun η hη=>hσ.eventually (hClose η hη))
    (hσ.eventually (hFarFormula.mono fun _ h=>h.1))
    (fun j=>hJhol (σ j))
    (hσ.eventually (hFarFormula.mono fun _ h=>h.2.2))
    (fun j=>(hN _ (hNN j)).2.2)
    (hMark.comp hσ)
  obtain ⟨n,hn⟩:=eventually_atTop.1 hTail
  apply eventually_atTop.2
  refine ⟨n+N,?_⟩
  intro j hj
  have heq:σ (j-N)=j:=by dsimp[σ];omega
  have hnj:n≤j-N:=by omega
  have hEq:=hn _ hnj
  rw[heq] at hEq
  exact ⟨hEq.1,actual_high_quotient_identity_extend hd (hy j) hs (hsa.trans haℓ)
    (hLhol j) hEq.2.1,hEq.2.2⟩
end GeneralMultibrot.ActualPrimitiveMovingLabelGermFromCutoffHigh
