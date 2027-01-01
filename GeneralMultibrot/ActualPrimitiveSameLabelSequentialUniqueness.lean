/- Sequential same fixed-label uniqueness: the true joint marked charts
and one actual full exterior conjugacy supply the round logarithm,
zero-twist condition, uniform physical pullbacks, normalized germ.
No separately assumed comparison continuity, phase compatibility or
affine root removal. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveSameLabelRoundJoint
public import GeneralMultibrot.ActualPrimitiveNearIdentityRoundLog
public import GeneralMultibrot.ActualPrimitiveTanGermIdentity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveSameLabelRoundJoint
open GeneralMultibrot.ActualPrimitiveSameLabelRoundComparison
open GeneralMultibrot.ActualPrimitiveNearIdentityRoundLog
open GeneralMultibrot.ActualPrimitiveZeroTwistProductUniqueness
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveTanGermIdentity
namespace GeneralMultibrot.ActualPrimitiveSameLabelSequentialUniqueness
set_option maxHeartbeats 10000000

/-- The actual fixed degree admits a positive normalized root
isolation radius. No bound uniform in d is needed. -/
theorem actual_normalized_root_isolation {d:ℕ}(hd:2≤d):
    ∃ε>0,∀ζ:ℂ,ζ∈ball (1:ℂ) ε→ζ^(d-1)=1→ζ=1:=by
  let P:Polynomial ℂ:=Polynomial.X^(d-1)-Polynomial.C 1
  let S:Set ℂ:={ζ|P.IsRoot ζ}
  have hP:P≠0:=Polynomial.X_pow_sub_C_ne_zero (by omega:d-1>0) (1:ℂ)
  have hS:S.Finite:=Polynomial.finite_setOfPred_isRoot hP
  have hNear:(S\{(1:ℂ)})ᶜ∈𝓝 (1:ℂ):=
    hS.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ε,hε,hB⟩:=Metric.mem_nhds_iff.1 hNear
  refine ⟨ε,hε,?_⟩
  intro ζ hζ hz
  by_contra hn
  apply hB hζ
  refine ⟨?_,hn⟩
  change Polynomial.IsRoot P ζ
  simp[P,Polynomial.IsRoot.def,hz]

theorem actual_same_label_sequential_germ
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H₀ H₁ G:ℕ→ℂ≃ₜℂ}{H:ℂ≃ₜℂ}{β₀ β₁ βG:ℕ→BeltramiCoeff}
    (hH₀:∀j,IsQCAnalytic (H₀ j) (β₀ j))
    (hH₁:∀j,IsQCAnalytic (H₁ j) (β₁ j))
    (hG:∀j,IsQCAnalytic (G j) (βG j))
    (hH00:∀j,H₀ j 0=0)(hH10:∀j,H₁ j 0=0)(hG0:∀j,G j 0=0)(hH0:H 0=0)
    (hHy₀:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (H₀ j) z)
    (hHy₁:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (H₁ j) z)
    (hGI:∀z,Joint (fun j=>⇑(G j)) H z)
    (hH₀J:∀z,Joint (fun j=>⇑(H₀ j)) H z)
    (hH₁I:∀z,Joint (fun j=>⇑(H₁ j).symm) H.symm z)
    {f g:ℕ→ℂ→ℂ}(hf:∀j,Nrm d (f j))(hg:∀j,Nrm d (g j))
    {U₀ U₁:ℕ→Set ℂ}(hU₀:∀j,IsOpen (U₀ j))(hU₁:∀j,IsOpen (U₁ j))
    (hfD:∀j,DifferentiableOn ℂ (f j) (U₀ j))(hgD:∀j,DifferentiableOn ℂ (g j) (U₁ j))
    (hConj₀:∀j z,H₀ j z∈U₀ j→f j (H₀ j z)=H₀ j (criticalIter d y z))
    (hConj₁:∀j z,H₁ j z∈U₁ j→ g j (H₁ j z)=H₁ j (criticalIter d y z))
    {r a b R t ℓ u Rcap₀ Rcap₁:ℝ}
    (hr:1<r)(hra:r<a)(hat:a<t)(htb:t<b)(hbR:b<R)
    (haℓ:a<ℓ)(hℓt:ℓ<t)(htu:t<u)(huB:u<b)
    (hPowLow:t<ℓ^d)(hPowHigh:u^d≤b)
    (huCap₀:u<Rcap₀)(huCap₁:u<Rcap₁)
    (hCap₀:∀j z,Real.exp (greenPotential d y z)<Rcap₀→H₀ j z∈U₀ j)
    (hCap₁:∀j z,Real.exp (greenPotential d y z)<Rcap₁→H₁ j z∈U₁ j)
    {J:ℕ→ℂ→ℂ}
    (hJ:∀j,DifferentiableOn ℂ (J j)
      (H₀ j '' {z:ℂ|z∉filledJuliaSet d y∧ℓ<‖globalPhi d hd y z‖}))
    (hJG:∀j,∀z∉filledJuliaSet d y,a≤‖globalPhi d hd y z‖→J j (H₀ j z)=G j z)
    (hComp:∀j w,ℓ<‖w‖→‖w‖<u→
      J j (f j (H₀ j (globalChi d hd y w)))=
        g j (J j (H₀ j (globalChi d hd y w))))
    :∀ᶠ j in atTop,f j=ᶠ[𝓝 (0:ℂ)]g j:=by
  obtain ⟨ε,hε,hIso⟩:=actual_normalized_root_isolation hd
  obtain ⟨A,β,hA,hA0,hAJ,hUniform,hOuter⟩:=actual_same_label_round_joint hd hy
    hH₁ hG hH10 hG0 hGI hH₁I hr hra (hat.trans htb).le hJG
  obtain ⟨η,hη,hLog⟩:=actual_small_principal_log_collar hd hr hra hat htb hbR (htu.trans huCap₁)
  let χ:=globalChi d hd y
  let φ:=globalPhi d hd y
  have hℓ:1<ℓ:=hr.trans (hra.trans haℓ)
  let w:ℂ:=(ℓ+1:ℝ)
  have hw:ℓ<‖w‖:=by
    change ℓ<‖((ℓ+1:ℝ):ℂ)‖
    rw[Complex.norm_real,Real.norm_of_nonneg (by linarith)];linarith
  let x:=χ w
  have hRound(v:ℂ)(hv:1<‖v‖):(y,v)∈dynamicalRound d:=by
    change Real.exp (greenPotential d y 0)<‖v‖
    rwa[greenPotential_zero_of_mem hd hy,Real.exp_zero]
  have hChiOut(v:ℂ)(hv:1<‖v‖):χ v∉filledJuliaSet d y:=by
    have hh:χ v∈{z:ℂ|greenPotential d y 0<greenPotential d y z}:=
      (globalChart d hd).chi_maps (y,v) (hRound v hv)
    rwa[actual_domain_eq_basin d hd hy] at hh
  have hChiPhi(v:ℂ)(hv:1<‖v‖):φ (χ v)=v:=
    (globalChart d hd).phi_chi (y,v) (hRound v hv)
  have hHeight(v:ℂ)(hv:1<‖v‖):
      Real.exp (greenPotential d y (χ v))=‖v‖:=by
    have hDom:(y,χ v)∈dynamicalDomain d:=by
      change greenPotential d y 0<greenPotential d y (χ v)
      rw[greenPotential_zero_of_mem hd hy]
      exact greenPotential_pos_of_not_mem_filled hd (hChiOut v hv)
    have he:= (globalChart d hd).phi_norm (y,χ v) hDom
    change ‖φ (χ v)‖=_ at he
    rw[hChiPhi v hv] at he
    exact he.symm
  have hx:x∉filledJuliaSet d y:=hChiOut _ (hℓ.trans hw)
  have hxR:ℓ<‖φ x‖:=by dsimp[x];rwa[hChiPhi _ (hℓ.trans hw)]
  have hx0:x≠0:=fun he=>hx (he.symm ▸ (mem_multibrotSet_iff_zero_mem_filled d y).1 hy)
  have hHx:H x≠0:=fun he=>hx0 (H.injective (he.trans hH0.symm))
  have hMarkLim:Tendsto (fun j=>G j x/H₀ j x) atTop (𝓝 (1:ℂ)):=by
    have hv:=(hGI x).pt.div (hH₀J x).pt hHx
    rw [div_self hHx] at hv
    exact hv
  have hMark:∀ᶠ j in atTop,J j (H₀ j x)/H₀ j x∈ball (1:ℂ) ε:=by
    filter_upwards[hMarkLim.eventually_mem (ball_mem_nhds _ hε)] with j hj
    rw[hJG j x hx ((haℓ.trans hxR).le)]
    exact hj
  filter_upwards[hOuter,hUniform η hη,hUniform (Rcap₁-u) (sub_pos.2 huCap₁),hMark] with j hO hClose hCapClose hMarkj
  obtain ⟨hFar,hFormula,hJA⟩:=hO
  obtain ⟨hHK,hSphere,L,hL,hLogE,hSmall⟩:=hLog (A j) (A j).continuous.continuousOn hClose
  have hFar1(v:ℂ)(hv:a≤‖v‖):1<‖A j v‖:=hr.trans (hFar v hv)
  have hCompPower:∀v,ℓ<‖v‖→‖v‖<u→A j (v^d)=(A j v)^d:=
    actual_round_power_from_same_label hd hy (hr.trans hra) haℓ
      (hat.trans hPowLow) hFar1 hJA
      (fun v hv₁ hv₂=>hConj₀ j _ (hCap₀ j _ (by
        rw[hHeight v (hℓ.trans hv₁)];exact hv₂.trans huCap₀)))
      (fun v hv₁ hv₂=>hConj₁ j _ (hCap₁ j _ (by
        have hvA:a≤‖v‖:=(haℓ.trans hv₁).le
        have hvB:‖v‖≤b:=(hv₂.trans huB).le
        rw[hHeight _ (hFar1 _ hvA)]
        have hUp:=norm_add_le (A j v-v) v
        rw[sub_add_cancel] at hUp
        linarith[hCapClose v hvA hvB])))
      (hComp j)
  exact actual_same_model_zero_twist_normalized_germ hd hy (hH₀ j) (hH₁ j) (hA j)
    (hA0 j) (hH00 j) (hH10 j) (hHy₀ j) (hHy₁ j) (hf j) (hg j)
    (hU₀ j) (hU₁ j) (hfD j) (hgD j) (hConj₀ j) (hConj₁ j)
    hr hra hat htb hbR haℓ hℓt htu huB hPowLow hPowHigh hHK
    (fun z hz=>hCap₀ j z (hz.trans (htu.trans huCap₀)))
    (hr.trans (hra.trans (hat.trans (htu.trans huCap₁)))) hSphere (hCap₁ j)
    hL hLogE hSmall hCompPower (hJ j)
    (fun z hz hzR=>hJA z hz ((haℓ.trans hzR).le)) hIso hx hxR hMarkj
end GeneralMultibrot.ActualPrimitiveSameLabelSequentialUniqueness
