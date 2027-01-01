/- Literal moving-label normalized germ comparison. Actual candidate
raw QC limits may disagree with the corrected hybrid on changing
filled interiors. The common high cutoff and model exterior cross
coordinates, true cap occupancy, and one marked ray suffice. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedMovedCutoffComparison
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
open GeneralMultibrot.ActualPrimitiveFixedMovedCutoffComparison
open GeneralMultibrot.ActualPrimitiveVaryingLabelRoundExterior
open GeneralMultibrot.ActualPrimitiveVaryingLabelOuterRoundHighIdentity
open GeneralMultibrot.ActualPrimitiveHighIdentityExtend
namespace GeneralMultibrot.ActualPrimitiveFixedMovedGermComparison
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_fixed_moved_germ_comparison
    {d:ℕ}(hd:2≤d){y₀ aModel:ℂ}(hy₀:y₀∈multibrotSet d)(hy:aModel∈multibrotSet d)
    {H Hstar Φstar:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)(hHstar0:Hstar 0=0)
    {H₀ H₁ Φ:ℕ→ℂ≃ₜℂ}{β₀ β₁ βΦ:ℕ→BeltramiCoeff}
    (hH₀:∀j,IsQCAnalytic (H₀ j) (β₀ j))(hH₁:∀j,IsQCAnalytic (H₁ j) (β₁ j))
    (hΦ:∀j,IsQCAnalytic (Φ j) (βΦ j))
    (hH00:∀j,H₀ j 0=0)(hH10:∀j,H₁ j 0=0)(hΦ0:∀j,Φ j 0=0)
    (hΦJ:∀z,Joint (fun j=>⇑(Φ j)) Φstar z)
    (hExtInv:∀z,Joint (fun j=>⇑((H₁ j).symm)) Hstar.symm z)
    (hExt₀:∀z,Joint (fun j=>⇑(H₀ j)) Hstar z)
    (hHy₀:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d aModel→DifferentiableAt ℂ (H₀ j) z)
    (hHy₁:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d aModel→DifferentiableAt ℂ (H₁ j) z)
    {f g:ℕ→ℂ→ℂ}(hf:∀j,Nrm d (f j))(hg:∀j,Nrm d (g j))
    {U₀ U₁:ℕ→Set ℂ}(hU₀:∀j,IsOpen (U₀ j))(hU₁:∀j,IsOpen (U₁ j))
    (hfD:∀j,DifferentiableOn ℂ (f j) (U₀ j))(hgD:∀j,DifferentiableOn ℂ (g j) (U₁ j))
    (hConj₀:∀j z,H₀ j z∈U₀ j→f j (H₀ j z)=H₀ j (criticalIter d aModel z))
    (hConj₁:∀j z,H₁ j z∈U₁ j→ g j (H₁ j z)=H₁ j (criticalIter d aModel z))
    {r a b R t ℓ u Rcap₀ Rcap₁ s:ℝ}
    (hr:1<r)(hra:r<a)(hat:a<t)(htb:t<b)(hbR:b<R)
    (haℓ:a<ℓ)(hℓt:ℓ<t)(htu:t<u)(huB:u<b)
    (hPowLow:t<ℓ^d)(hPowHigh:u^d≤b)(hs:0<s)(hsa:Real.exp s<a)
    (huCap₀:u<Rcap₀)(huCap₁:u<Rcap₁)
    (hCap₀:∀ᶠ j in atTop,∀z,Real.exp (greenPotential d aModel z)<Rcap₀→H₀ j z∈U₀ j)
    (hCap₁:∀ᶠ j in atTop,∀z,Real.exp (greenPotential d aModel z)<Rcap₁→H₁ j z∈U₁ j)
    (hHighstar:∀z,s<greenPotential d aModel z→
      Hstar z=Φstar (H (cross d hd aModel y₀ z)))
    {L:ℕ→ℂ→ℂ}
    (hLhol:∀j,DifferentiableOn ℂ (L j) (H₀ j '' {z:ℂ|s<greenPotential d aModel z}))
    (hL:∀j z,s<greenPotential d aModel z→L j (H₀ j z)=Φ j (H (cross d hd aModel y₀ z)))
    (hComp:∀ᶠ j in atTop,∀w,ℓ<‖w‖→‖w‖<u→
      L j (f j (H₀ j (globalChi d hd aModel w)))=
        g j (L j (H₀ j (globalChi d hd aModel w)))) :
    ∀ᶠ j in atTop,(f j=ᶠ[𝓝 (0:ℂ)]g j)∧
      (∀z,s<greenPotential d aModel z→L j (H₀ j z)=H₀ j z)∧
      ∀z∈filledJuliaSet d aModel,H₀ j z=H₁ j z:=by
  have hNorm(j:ℕ)(z:ℂ)(hz:z∉filledJuliaSet d aModel):
      ‖globalPhi d hd aModel z‖=Real.exp (greenPotential d aModel z):=
    (globalChart d hd).phi_norm (aModel,z) (by
      change greenPotential d aModel 0<greenPotential d aModel z
      rw[greenPotential_zero_of_mem hd hy]
      exact greenPotential_pos_of_not_mem_filled hd hz)
  obtain ⟨G,βG,hG,hG0,hGExt,hExt⟩:=
    actual_fixed_moved_cutoff_comparison hd hy₀ hy hH hH0 hΦ hΦ0 hΦJ hExtInv
      hr hra hsa hHighstar (b:=b)
  have hHigh(j:ℕ)(z:ℂ)(hz:z∉filledJuliaSet d aModel)
      (hFar:a≤‖globalPhi d hd aModel z‖):L j (H₀ j z)=G j z:=by
    rw[hGExt j z hz hFar,hL]
    exact Real.exp_lt_exp.mp (hsa.trans_le (hFar.trans_eq (hNorm j z hz)))
  obtain ⟨A,βA,hA,hA0,hClose,hFarFormula⟩:=
    actual_varying_label_round_exterior hd hy (fun _=>hy) tendsto_const_nhds hH₁ hG hH10 hG0
      hr hra (hat.trans htb).le hExt hHigh
  have hJhol:∀j,DifferentiableOn ℂ (L j)
      (H₀ j '' {z:ℂ|z∉filledJuliaSet d aModel∧ℓ<‖globalPhi d hd aModel z‖}):=by
    intro j
    apply (hLhol j).mono
    apply image_mono
    intro z hz
    exact Real.exp_lt_exp.mp ((hsa.trans haℓ).trans (hz.2.trans_eq (hNorm j z hz.1)))
  let w:ℂ:=((ℓ+1:ℝ):ℂ)
  have hℓ:1<ℓ:=hr.trans (hra.trans haℓ)
  have hw:ℓ<‖w‖:=by dsimp[w];rw[Complex.norm_real,Real.norm_of_nonneg (by linarith)];linarith
  let x:ℂ:=globalChi d hd aModel w
  have hRound:(aModel,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d aModel 0)<‖w‖
    rw[greenPotential_zero_of_mem hd hy,Real.exp_zero]
    exact hℓ.trans hw
  have hXOut:x∉filledJuliaSet d aModel:=by
    have hh:x∈{z:ℂ|greenPotential d aModel 0<greenPotential d aModel z}:=
      (globalChart d hd).chi_maps (aModel,w) hRound
    rwa[actual_domain_eq_basin d hd hy] at hh
  have hXPhi:globalPhi d hd aModel x=w:=(globalChart d hd).phi_chi (aModel,w) hRound
  have hXHigh:s<greenPotential d aModel x:=by
    apply Real.exp_lt_exp.mp
    rw[←hNorm 0 _ hXOut,hXPhi]
    exact hsa.trans (haℓ.trans hw)
  have hDeno:Tendsto (fun j=>H₀ j x) atTop (𝓝 (Hstar x)):=(hExt₀ x).pt
  have hNume:Tendsto (fun j=>L j (H₀ j x)) atTop (𝓝 (Hstar x)):=by
    have he: Tendsto (fun j=>Φ j (H (cross d hd aModel y₀ x))) atTop
        (𝓝 (Φstar (H (cross d hd aModel y₀ x)))):=(hΦJ _).pt
    rw[←hHighstar _ hXHigh] at he
    exact he.congr (fun j=>(hL j _ hXHigh).symm)
  have hxNZ:x≠0:=fun he=>hXOut (he.symm ▸ (mem_multibrotSet_iff_zero_mem_filled d aModel).1 hy)
  have hMarkNZ:Hstar x≠0:=fun he=>hxNZ (Hstar.injective (he.trans hHstar0.symm))
  have hMark:Tendsto (fun j=>L j (H₀ j x)/H₀ j x) atTop (𝓝 1):=by
    simpa[div_self hMarkNZ] using! hNume.div hDeno hMarkNZ
  have hAll:=hCap₀.and (hCap₁.and hComp)
  obtain ⟨N,hN⟩:=eventually_atTop.1 hAll
  let σ:ℕ→ℕ:=fun j=>j+N
  have hσ:Tendsto σ atTop atTop:=tendsto_add_atTop_nat N
  have hNN(j:ℕ):N≤σ j:=by dsimp[σ];omega
  have hTail:=actual_varying_label_normalized_germ_high_from_outer_round hd
    (fun _=>hy) (fun j=>hH₀ (σ j)) (fun j=>hH₁ (σ j)) (fun j=>hA (σ j))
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
  exact ⟨hEq.1,actual_high_quotient_identity_extend hd hy hs (hsa.trans haℓ)
    (hLhol j) hEq.2.1,hEq.2.2⟩
end GeneralMultibrot.ActualPrimitiveFixedMovedGermComparison
