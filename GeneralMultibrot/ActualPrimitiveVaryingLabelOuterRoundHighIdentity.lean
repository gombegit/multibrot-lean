/- Moving-label normalized same-class comparison needs ONLY the
actual outer round map close to identity, actual positive-height cap
inclusions and a single normalized exterior mark. The target model
may vary at every j. This is the pointwise zero-twist theorem with
uniform collar constants, not a claim of global hybrid convergence
through disappearing filled interiors. -/
module
public import GeneralMultibrot.ActualPrimitiveSameLabelSequentialUniqueness
public import GeneralMultibrot.ActualPrimitiveZeroTwistProductHighIdentity
public import GeneralMultibrot.ActualPrimitiveSameLabelRoundComparison
public import GeneralMultibrot.ActualPrimitiveNearIdentityRoundLog

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveSameLabelSequentialUniqueness
open GeneralMultibrot.ActualPrimitiveSameLabelRoundComparison
open GeneralMultibrot.ActualPrimitiveNearIdentityRoundLog
open GeneralMultibrot.ActualPrimitiveZeroTwistProductUniqueness
open GeneralMultibrot.ActualPrimitiveZeroTwistProductHighIdentity
namespace GeneralMultibrot.ActualPrimitiveVaryingLabelOuterRoundHighIdentity
set_option autoImplicit false
set_option maxHeartbeats 550000

theorem actual_varying_label_normalized_germ_high_from_outer_round
    {d:ℕ}(hd:2≤d){y:ℕ→ℂ}(hy:∀j,y j∈multibrotSet d)
    {H₀ H₁ A:ℕ→ℂ≃ₜℂ}{β₀ β₁ βA:ℕ→BeltramiCoeff}
    (hH₀:∀j,IsQCAnalytic (H₀ j) (β₀ j))(hH₁:∀j,IsQCAnalytic (H₁ j) (β₁ j))
    (hA:∀j,IsQCAnalytic (A j) (βA j))
    (hH00:∀j,H₀ j 0=0)(hH10:∀j,H₁ j 0=0)(hA0:∀j,A j 0=0)
    (hHy₀:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (y j)→DifferentiableAt ℂ (H₀ j) z)
    (hHy₁:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (y j)→DifferentiableAt ℂ (H₁ j) z)
    {f g:ℕ→ℂ→ℂ}(hf:∀j,Nrm d (f j))(hg:∀j,Nrm d (g j))
    {U₀ U₁:ℕ→Set ℂ}(hU₀:∀j,IsOpen (U₀ j))(hU₁:∀j,IsOpen (U₁ j))
    (hfD:∀j,DifferentiableOn ℂ (f j) (U₀ j))(hgD:∀j,DifferentiableOn ℂ (g j) (U₁ j))
    (hConj₀:∀j z,H₀ j z∈U₀ j→f j (H₀ j z)=H₀ j (criticalIter d (y j) z))
    (hConj₁:∀j z,H₁ j z∈U₁ j→ g j (H₁ j z)=H₁ j (criticalIter d (y j) z))
    {r a b R t ℓ u Rcap₀ Rcap₁:ℝ}
    (hr:1<r)(hra:r<a)(hat:a<t)(htb:t<b)(hbR:b<R)
    (haℓ:a<ℓ)(hℓt:ℓ<t)(htu:t<u)(huB:u<b)
    (hPowLow:t<ℓ^d)(hPowHigh:u^d≤b)
    (huCap₀:u<Rcap₀)(huCap₁:u<Rcap₁)
    (hCap₀:∀j z,Real.exp (greenPotential d (y j) z)<Rcap₀→H₀ j z∈U₀ j)
    (hCap₁:∀j z,Real.exp (greenPotential d (y j) z)<Rcap₁→H₁ j z∈U₁ j)
    (hRoundClose:∀η>0,∀ᶠ j in atTop,∀w,a≤‖w‖→‖w‖≤b→‖A j w-w‖<η)
    (hFar:∀ᶠ j in atTop,∀w,a≤‖w‖ → r<‖A j w‖)
    {J:ℕ→ℂ→ℂ}
    (hJ:∀j,DifferentiableOn ℂ (J j)
      (H₀ j '' {z:ℂ|z∉filledJuliaSet d (y j)∧ℓ<‖globalPhi d hd (y j) z‖}))
    (hFormula:∀ᶠ j in atTop,∀z∉filledJuliaSet d (y j),a≤‖globalPhi d hd (y j) z‖→
      J j (H₀ j z)=H₁ j (globalChi d hd (y j) (A j (globalPhi d hd (y j) z))))
    (hComp:∀j w,ℓ<‖w‖→‖w‖<u→
      J j (f j (H₀ j (globalChi d hd (y j) w)))=
        g j (J j (H₀ j (globalChi d hd (y j) w))))
    (hMark:Tendsto (fun j=>let x:=globalChi d hd (y j) ((ℓ+1:ℝ):ℂ)
      J j (H₀ j x)/H₀ j x) atTop (𝓝 (1:ℂ))):
    ∀ᶠ j in atTop,(f j=ᶠ[𝓝 (0:ℂ)]g j)∧
      (∀z∉filledJuliaSet d (y j),ℓ<‖globalPhi d hd (y j) z‖→J j (H₀ j z)=H₀ j z)∧
      ∀z∈filledJuliaSet d (y j),H₀ j z=H₁ j z:=by
  obtain ⟨ε,hε,hIso⟩:=actual_normalized_root_isolation hd
  obtain ⟨η,hη,hLog⟩:=actual_small_principal_log_collar hd hr hra hat htb hbR (htu.trans huCap₁)
  have hℓ:1<ℓ:=hr.trans (hra.trans haℓ)
  let w:ℂ:=(ℓ+1:ℝ)
  have hw:ℓ<‖w‖:=by
    change ℓ<‖((ℓ+1:ℝ):ℂ)‖
    rw[Complex.norm_real,Real.norm_of_nonneg (by linarith)];linarith
  filter_upwards[hFar,hFormula,hRoundClose η hη,hRoundClose (Rcap₁-u) (sub_pos.2 huCap₁),
    hMark.eventually_mem (ball_mem_nhds _ hε)] with j hFarj hForm hClose hCapClose hMarkj
  let χ:=globalChi d hd (y j)
  let φ:=globalPhi d hd (y j)
  let x:=χ w
  have hRound(v:ℂ)(hv:1<‖v‖):(y j,v)∈dynamicalRound d:=by
    change Real.exp (greenPotential d (y j) 0)<‖v‖
    rwa[greenPotential_zero_of_mem hd (hy j),Real.exp_zero]
  have hChiOut(v:ℂ)(hv:1<‖v‖):χ v∉filledJuliaSet d (y j):=by
    have hh:χ v∈{z:ℂ|greenPotential d (y j) 0<greenPotential d (y j) z}:=
      (globalChart d hd).chi_maps (y j,v) (hRound v hv)
    rwa[actual_domain_eq_basin d hd (hy j)] at hh
  have hChiPhi(v:ℂ)(hv:1<‖v‖):φ (χ v)=v:=
    (globalChart d hd).phi_chi (y j,v) (hRound v hv)
  have hHeight(v:ℂ)(hv:1<‖v‖):Real.exp (greenPotential d (y j) (χ v))=‖v‖:=by
    have hDom:(y j,χ v)∈dynamicalDomain d:=by
      change greenPotential d (y j) 0<greenPotential d (y j) (χ v)
      rw[greenPotential_zero_of_mem hd (hy j)]
      exact greenPotential_pos_of_not_mem_filled hd (hChiOut v hv)
    have he:=(globalChart d hd).phi_norm (y j,χ v) hDom
    change ‖φ (χ v)‖=Real.exp (greenPotential d (y j) (χ v)) at he
    rw[hChiPhi v hv] at he
    exact he.symm
  have hx:x∉filledJuliaSet d (y j):=hChiOut _ (hℓ.trans hw)
  have hxR:ℓ<‖φ x‖:=by dsimp[x];rwa[hChiPhi _ (hℓ.trans hw)]
  have hFar1(v:ℂ)(hv:a≤‖v‖):1<‖A j v‖:=hr.trans (hFarj v hv)
  obtain ⟨hHK,hSphere,L,hL,hLogE,hSmall⟩:=hLog (A j) (A j).continuous.continuousOn hClose
  have hCompPower:∀v,ℓ<‖v‖→‖v‖<u→A j (v^d)=(A j v)^d:=
    actual_round_power_from_same_label hd (hy j) (hr.trans hra) haℓ
      (hat.trans hPowLow) hFar1 hForm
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
  exact actual_same_model_zero_twist_normalized_germ_high hd (hy j) (hH₀ j) (hH₁ j) (hA j)
    (hA0 j) (hH00 j) (hH10 j) (hHy₀ j) (hHy₁ j) (hf j) (hg j)
    (hU₀ j) (hU₁ j) (hfD j) (hgD j) (hConj₀ j) (hConj₁ j)
    hr hra hat htb hbR haℓ hℓt htu huB hPowLow hPowHigh hHK
    (fun z hz=>hCap₀ j z (hz.trans (htu.trans huCap₀)))
    (hr.trans (hra.trans (hat.trans (htu.trans huCap₁)))) hSphere (hCap₁ j)
    hL hLogE hSmall hCompPower (hJ j)
    (fun z hz hzR=>hForm z hz ((haℓ.trans hzR).le)) hIso hx hxR hMarkj

end GeneralMultibrot.ActualPrimitiveVaryingLabelOuterRoundHighIdentity
