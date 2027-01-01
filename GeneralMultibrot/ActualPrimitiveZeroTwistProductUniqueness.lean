/- Exact conditional normalized-germ uniqueness from a single same-model
outer marked comparison. Derives all finite QC stages and their common
physical domain from actual radius bounds; no arbitrary tower/compactness
input. The actual projector must still supply one full exterior comparison
and the strict inner/outer collar data. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveOuterPreservingZeroTwist
public import GeneralMultibrot.ActualPrimitiveModelTowerAffineLimit
public import GeneralMultibrot.ActualPrimitiveModelAffineNormalizedGerm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot TauCeti
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualPrimitiveOuterPreservingZeroTwist
open GeneralMultibrot.ActualPrimitiveModelZeroTwistTower
open GeneralMultibrot.ActualPrimitiveModelTowerPhysicalConformality
open GeneralMultibrot.ActualPrimitiveModelTowerAffineLimit
open GeneralMultibrot.ActualPrimitiveModelAffineNormalizedGerm
open GeneralMultibrot.ActualAKLSClosedDiskSew GeneralMultibrot.ActualPrimitiveBanachSlice
namespace GeneralMultibrot.ActualPrimitiveZeroTwistProductUniqueness
set_option maxHeartbeats 9000000

theorem actual_closed_disk_image_bound
    {A:ℂ≃ₜℂ}{r R:ℝ}(hr:0<r)(hR:0<R)
    (h:∀w,‖w‖=r→‖A w‖<R):
    ∀w,‖w‖≤r→‖A w‖<R:=by
  have hS:A ''sphere (0:ℂ) r⊆ball (0:ℂ) R:=by
    rintro z ⟨w,hw,rfl⟩
    exact mem_ball_zero_iff.2 (h w (mem_sphere_zero_iff_norm.1 hw))
  have hD:A ''closedBall (0:ℂ) r⊆ball (0:ℂ) R:=by
    rw[←TauCeti.filledHull_sphere _ hr.le,GeneralMultibrot.ActualAKLSLocalNetworkGlobalQC.actual_homeomorph_image_filledHull]
    exact (TauCeti.filledHull_mono hS).trans
      (((convex_ball (0:ℂ) R).isSimplyConnected ⟨0,mem_ball_self hR⟩).filledHull_subset isOpen_ball)
  exact fun w hw=>mem_ball_zero_iff.1 (hD (mem_image_of_mem A (mem_closedBall_zero_iff.2 hw)))

theorem actual_same_model_zero_twist_normalized_germ
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H₀ H₁ A:ℂ≃ₜℂ}{β₀ β₁ βA:BeltramiCoeff}
    (hH₀:IsQCAnalytic H₀ β₀)(hH₁:IsQCAnalytic H₁ β₁)
    (hA:IsQCAnalytic A βA)(hA0:A 0=0)(hH00:H₀ 0=0)(hH10:H₁ 0=0)
    (hHy₀:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₀ z)
    (hHy₁:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₁ z)
    {f g:ℂ→ℂ}(hf:Nrm d f)(hg:Nrm d g)
    {U₀ U₁:Set ℂ}(hU₀:IsOpen U₀)(hU₁:IsOpen U₁)
    (hfD:DifferentiableOn ℂ f U₀)(hgD:DifferentiableOn ℂ g U₁)
    (hConj₀:∀z,H₀ z∈U₀→f (H₀ z)=H₀ (criticalIter d y z))
    (hConj₁:∀z,H₁ z∈U₁→ g (H₁ z)=H₁ (criticalIter d y z))
    {r a b R t ℓ u:ℝ}(hr:1<r)(hra:r<a)(hat:a<t)(htb:t<b)(hbR:b<R)
    (haℓ:a<ℓ)(hℓt:ℓ<t)(htu:t<u)(huB:u<b)
    (hPowLow:t<ℓ^d)(hPowHigh:u^d≤b)
    (hHK:∀w:ℂ,a≤‖w‖→‖w‖≤b → r<‖A w‖∧‖A w‖<R)
    (hCap₀:∀z,Real.exp (greenPotential d y z)<t→H₀ z∈U₀)
    {Rcap:ℝ}(hRcap:1<Rcap)
    (hSphere:∀w,‖w‖=t→‖A w‖<Rcap)
    (hCap₁:∀z,Real.exp (greenPotential d y z)<Rcap→H₁ z∈U₁)
    {L:ℂ→ℂ}(hL:ContinuousOn L {w:ℂ|a≤‖w‖∧‖w‖≤b})
    (hLog:∀w:ℂ,a≤‖w‖→‖w‖≤b→Complex.exp (L w)=A w/w)
    (hSmall:∀w,a≤‖w‖→‖w‖≤b→‖L w‖<Real.pi/(2*(d:ℝ)))
    (hConj:∀w,ℓ<‖w‖→‖w‖<u→A (w^d)=(A w)^d)
    {J:ℂ→ℂ}
    (hJ:DifferentiableOn ℂ J
      (H₀ '' {z:ℂ|z∉filledJuliaSet d y∧ℓ<‖globalPhi d hd y z‖}))
    (hJA:∀z∉filledJuliaSet d y,ℓ<‖globalPhi d hd y z‖→
      J (H₀ z)=H₁ (globalChi d hd y (A (globalPhi d hd y z))))
    {ε:ℝ}(hIso:∀ζ:ℂ,ζ∈ball (1:ℂ) ε→ζ^(d-1)=1→ζ=1)
    {x:ℂ}(hx:x∉filledJuliaSet d y)(hxR:ℓ<‖globalPhi d hd y x‖)
    (hMark:J (H₀ x)/H₀ x∈ball (1:ℂ) ε):
    f=ᶠ[𝓝 (0:ℂ)]g:=by
  obtain ⟨G,γ,K,hK,hG,hGK,hG0,hOut,hPow,ρ,hρ,hIn⟩:=
    actual_outer_preserving_zero_twist_tower hd hA hA0 hr hra hat htb hbR
      haℓ hℓt htu huB hPowLow hPowHigh hHK hL hLog hSmall hConj
  obtain ⟨B,δ,hB,hBK,hBId,hBφ,hBU,hBOut,hBPow,hBIn⟩:=
    actual_model_zero_twist_tower hd hy hG hGK hρ hIn hPow
      (fun n w hw=>(hOut n w hw).trans (hOut 0 w hw).symm)
  let C:=filledJuliaSet d y
  let φ:=globalPhi d hd y
  let χ:=globalChi d hd y
  have hℓ:1<ℓ:=hr.trans (hra.trans haℓ)
  have ht:1<t:=hℓ.trans hℓt
  have hR:1<R:=ht.trans (htb.trans hbR)
  have h0:(0:ℂ)∈C:=(mem_multibrotSet_iff_zero_mem_filled d y).1 hy
  have hGreen (z:ℂ)(hz:z∉C):‖φ z‖=Real.exp (greenPotential d y z):=
    (globalChart d hd).phi_norm (y,z) (by
      change greenPotential d y 0<greenPotential d y z
      rw[greenPotential_zero_of_mem hd hy];exact greenPotential_pos_of_not_mem_filled hd hz)
  have hBNot (n:ℕ)(z:ℂ)(hz:z∉C):B n z∉C:=by
    change B n z∈(filledJuliaSet d y)ᶜ
    rw [←hBU n]
    exact mem_image_of_mem (B n) hz
  have hGbound (n:ℕ)(w:ℂ)(hw:‖w‖≤t):‖G n w‖<Rcap:=
    actual_closed_disk_image_bound (zero_lt_one.trans ht) (zero_lt_one.trans hRcap)
      (fun v hv=>by
        rw[hOut n v (hv.symm ▸ hℓt)]
        exact hSphere v hv) w hw
  have hS:∀n,∀z∉C,‖φ z‖<t→H₀ z∈U₀∧H₁ (B (n+1) z)∈U₁:=by
    intro n z hz hzt
    refine ⟨hCap₀ z (by rwa[←hGreen z hz]),hCap₁ _ ?_⟩
    rw[←hGreen _ (hBNot _ _ hz)]
    unfold φ
    rw[hBφ _ z hz]
    exact hGbound _ _ hzt.le
  let O: Set ℂ:={z:ℂ|z∉C∧ℓ<‖φ z‖}
  have hOEq:EqOn ((H₀.symm.trans (B 0)).trans H₁) J (H₀ ''O):=by
    rintro w ⟨z,hz,rfl⟩
    change H₁ (B 0 (H₀.symm (H₀ z)))=J (H₀ z)
    rw[H₀.symm_apply_apply,hJA z hz.1 hz.2]
    have hBack:χ (φ (B 0 z))=B 0 z:=(globalChart d hd).chi_phi (y,B 0 z) (by
      change greenPotential d y 0<greenPotential d y (B 0 z)
      rw[greenPotential_zero_of_mem hd hy]
      exact greenPotential_pos_of_not_mem_filled hd (hBNot 0 z hz.1))
    unfold χ φ at hBack
    rw[hBφ 0 z hz.1,hOut 0 _ hz.2] at hBack
    rw[hBack]
  have hOuter:DifferentiableOn ℂ ((H₀.symm.trans (B 0)).trans H₁) (H₀ ''O):=
    hJ.congr hOEq
  have hExt:=actual_model_tower_physical_eventual_holo hd hy hU₀ hU₁ hfD hgD
    hConj₀ hConj₁ hℓ hℓt hBU hBOut hBPow hS hOuter
  obtain ⟨F,«λ»,hLambdaArg,hF,hMatch,hFOut⟩:=actual_model_tower_affine_limit hd hy
    hH₀ hH₁ hHy₀ hHy₁ hK hB hBK hBId hBU
    (O:=O) (fun z hz=>hz.1) ⟨x,hx,hxR⟩
    (fun n z hz=>hBOut n z hz.1 hz.2) hExt
  have hKU₀ (z:ℂ)(hz:z∈C):H₀ z∈U₀:=hCap₀ z (by
    rw[greenPotential_zero_of_mem_filled hd hz,Real.exp_zero];exact ht)
  have hKU₁ (z:ℂ)(hz:z∈C):H₁ z∈U₁:=hCap₁ z (by
    rw[greenPotential_zero_of_mem_filled hd hz,Real.exp_zero];exact hRcap)
  have hfA:AnalyticAt ℂ f 0:=hfD.analyticAt (hU₀.mem_nhds (hH00 ▸ hKU₀ 0 h0))
  have hgA:AnalyticAt ℂ g 0:=hgD.analyticAt (hU₁.mem_nhds (hH10 ▸ hKU₁ 0 h0))
  have hx0:x≠0:=fun he=>hx (he.symm ▸ h0)
  have hq:H₀ x≠0:=fun he=>hx0 (H₀.injective (he.trans hH00.symm))
  have hMark':F (H₀ x)/H₀ x∈ball (1:ℂ) ε:=by
    rw[hFOut x ⟨hx,hxR⟩,←show J (H₀ x)=H₁ (B 0 x) by
      simpa using (hOEq (mem_image_of_mem H₀ (show x∈O from ⟨hx,hxR⟩))).symm]
    exact hMark
  exact (actual_model_affine_normalized_germ hd hy hLambdaArg hF hH00 hH10 hMatch
    hf hg hfA hgA (fun z hz=>hConj₀ z (hKU₀ z hz))
      (fun z hz=>hConj₁ z (hKU₁ z hz)) hIso hq hMark').2
end GeneralMultibrot.ActualPrimitiveZeroTwistProductUniqueness
