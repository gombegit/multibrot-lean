/- The normalized outer deck of an actual hybrid centralizer is
forced to be trivial for every nonzero model label. This uses the
actual zero-twist pullback tower with stable prescribed exterior
germ, and the already available global QC affine-limit theorem.
No Julia-null set, accessibility, or MLC premise. -/
module
public import GeneralMultibrot.ActualPrimitiveExteriorTowerStabilization
public import GeneralMultibrot.ActualPrimitiveModelZeroTwistTower
public import GeneralMultibrot.ActualPrimitiveModelTowerAffineLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveExteriorTowerStabilization
open GeneralMultibrot.ActualPrimitiveModelZeroTwistTower
open GeneralMultibrot.ActualPrimitiveModelTowerAffineLimit
open GeneralMultibrot.RigidityExteriorNormalization
namespace GeneralMultibrot.ActualPrimitiveExteriorDeckElimination
set_option autoImplicit false
set_option maxHeartbeats 5500000

theorem actual_exterior_tower_eventual
    {d:ℕ}(hd:2≤d){G:ℕ→ℂ≃ₜℂ}{A:ℂ→ℂ}
    (hA:ContinuousOn A {z:ℂ|1<‖z‖})(hAN:∀z,1<‖z‖→A z≠0)
    {ell t:ℝ}(hell:1<ell)(hlt:ell<t)
    (hOut:∀n z,ell<‖z‖→G n z=A z)
    (hPow:∀n z,‖z‖≤t→(G (n+1) z)^d=G n (z^d))
    (hAPow:∀z,1<‖z‖→‖z‖≤t→A (z^d)=(A z)^d)
    {w:ℂ}(hw:1<‖w‖):
    ∃k:ℕ,ell<‖w‖^(d^k)∧
      ∀n≥k,∀z,1<‖z‖→ell<‖z‖^(d^k)→G n z=A z:=by
  obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt ell hw
  obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt m (show 1<d by omega)
  have hBound:ell<‖w‖^(d^k):=hm.trans_le (pow_le_pow_right₀ hw.le hk.le)
  exact ⟨k,hBound,fun n hn z hz hzk=>
    actual_exterior_tower_exact_depth hd hA hAN hell hlt hOut hPow hAPow k n z hn hz hzk⟩

theorem actual_nonzero_model_centralizer_deck_eliminated
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)(hy0:y≠0)
    {C:ℂ≃ₜℂ}{βC:BeltramiCoeff}(hC:IsQCAnalytic C βC)
    (hC0:C 0=0)(hCy:C y=y)
    (hCore:C '' filledJuliaSet d y=filledJuliaSet d y)
    (hHybrid:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ C z)
    {ζ:ℂ}(hζ:‖ζ‖=1)
    {G:ℕ→ℂ≃ₜℂ}{β:ℕ→BeltramiCoeff}{K ell t ρ:ℝ}(hK:1≤K)
    (hG:∀n,IsQCAnalytic (G n) (β n))(hGK:∀n,(β n).K≤K)
    (hρ:1<ρ)(hInner:∀n w,‖w‖^(d^n)<ρ→G n w=w)
    (hell:1<ell)(hlt:ell<t)
    (hOut:∀n w,ell<‖w‖→G n w=ζ*globalPhi d hd y (C (globalChi d hd y w)))
    (hPow:∀n w,‖w‖≤t→(G (n+1) w)^d=G n (w^d))
    (hAPow:∀w,1<‖w‖→‖w‖≤t→
      ζ*globalPhi d hd y (C (globalChi d hd y (w^d)))=
        (ζ*globalPhi d hd y (C (globalChi d hd y w)))^d):
    ζ=1:=by
  let K₀:=filledJuliaSet d y
  let U:=K₀ᶜ
  let V:={w:ℂ|1<‖w‖}
  let φ:=globalPhi d hd y
  let χ:=globalChi d hd y
  let A:ℂ→ℂ:=fun w=>ζ*φ (C (χ w))
  have hUo:IsOpen U:=(isClosed_filledJuliaSet hd y).isOpen_compl
  have hVo:IsOpen V:=isOpen_lt continuous_const continuous_norm
  have hG0:=greenPotential_zero_of_mem hd hy
  have hDom(z:ℂ)(hz:z∈U):(y,z)∈dynamicalDomain d:=by
    change greenPotential d y 0<greenPotential d y z
    rw[hG0];exact greenPotential_pos_of_not_mem_filled hd hz
  have hRound(w:ℂ)(hw:w∈V):(y,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d y 0)<‖w‖
    rwa[hG0,Real.exp_zero]
  have hφ:DifferentiableOn ℂ φ U:=by
    change DifferentiableOn ℂ (globalPhi d hd y) (filledJuliaSet d y)ᶜ
    rw[←actual_domain_eq_basin d hd hy];exact differentiableOn_globalPhi d hd y
  have hχ:DifferentiableOn ℂ χ V:=globalChi_holomorphic d hd hy
  have hφnorm (z:ℂ)(hz:z∈U):‖φ z‖=Real.exp (greenPotential d y z):=
    (globalChart d hd).phi_norm (y,z) (hDom z hz)
  have hφm:MapsTo φ U V:=fun z hz=>by
    change 1<‖φ z‖
    rw[hφnorm z hz,←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (greenPotential_pos_of_not_mem_filled hd hz)
  have hχm:MapsTo χ V U:=by
    intro w hw
    have h:χ w∈{z:ℂ|greenPotential d y 0<greenPotential d y z}:=
      (globalChart d hd).chi_maps (y,w) (hRound w hw)
    rwa[actual_domain_eq_basin d hd hy] at h
  have hL:∀z∈U,χ (φ z)=z:=fun z hz=>(globalChart d hd).chi_phi (y,z) (hDom z hz)
  have hR:∀w∈V,φ (χ w)=w:=fun w hw=>(globalChart d hd).phi_chi (y,w) (hRound w hw)
  have hCU:C '' U=U:=by change C ''K₀ᶜ=K₀ᶜ;rw[C.image_compl,hCore]
  have hCm:MapsTo C U U:=fun z hz=>hCU ▸ mem_image_of_mem C hz
  have hCore' : C '' K₀ = K₀ := hCore
  have hCinv:MapsTo C.symm U U:=by
    intro z hz
    intro he
    exact hz (hCore' ▸ ⟨_,he,C.apply_symm_apply z⟩)
  have hA:ContinuousOn A V:=
    ((hφ.continuousOn.comp (C.continuous.continuousOn.comp hχ.continuousOn hχm)
      (fun z hz=>hCm (hχm hz))).const_mul _)
  have hζ0:ζ≠0:=by intro he;rw[he,norm_zero] at hζ;norm_num at hζ
  have hAN:∀w,1<‖w‖→A w≠0:=fun w hw=>
    mul_ne_zero hζ0 (norm_pos_iff.1 (zero_lt_one.trans (hφm (hCm (hχm hw)))))
  obtain ⟨B,γ,hB,hBK,hId,hBφ,hBU,hBOut,hBPow,hBInner⟩:=
    actual_model_zero_twist_tower (r:=ell) hd hy hG hGK hρ hInner hPow
      (fun n w hw=>(hOut n w hw).trans (hOut 0 w hw).symm)
  have hBExact(k n:ℕ)(hn:k≤n)(z:ℂ)(hz:z∈U)(hDepth:ell<‖φ z‖^(d^k)):
      B n z=χ (ζ*φ (C z)):=by
    have hBz:B n z∈U:=(show B n '' U = U from hBU n) ▸ mem_image_of_mem (B n) hz
    rw[←hL _ hBz,show φ (B n z) = G n (φ z) from hBφ n z hz,
      actual_exterior_tower_exact_depth hd hA hAN hell hlt hOut hPow hAPow
        k n (φ z) hn (hφm hz) hDepth]
    change χ (ζ*φ (C (χ (φ z))))=_
    rw[hL z hz]
  let O:={z:ℂ|z∈U∧ell<‖φ z‖}
  have hOn:O.Nonempty:=by
    let w:ℂ:=((ell+1:ℝ):ℂ)
    have hw:ell<‖w‖:=by
      dsimp[w];rw[Complex.norm_real,Real.norm_of_nonneg (by linarith)];linarith
    exact ⟨χ w,hχm (hell.trans hw),by rw[hR _ (hell.trans hw)];exact hw⟩
  have hExterior:∀w∉C ''K₀,∃W:Set ℂ,IsOpen W∧w∈W∧
      ∀ᶠ n in atTop,DifferentiableOn ℂ ((C.symm.trans (B n)).trans (Homeomorph.refl ℂ)) W:=by
    intro w hw
    have hwU:w∈U:=by rw [hCore'] at hw; exact hw
    have hwi:C.symm w∈U:=hCinv hwU
    obtain ⟨k,hk,_⟩:=actual_exterior_tower_eventual hd hA hAN hell hlt hOut hPow hAPow (hφm hwi)
    let W:={z:ℂ|z∈U∧ell<‖φ (C.symm z)‖^(d^k)}
    have hPc:ContinuousOn (fun z=>‖φ (C.symm z)‖^(d^k)) U:=
      ((hφ.continuousOn.comp C.symm.continuous.continuousOn hCinv).norm.pow _)
    have hWo:IsOpen W:=hPc.isOpen_inter_preimage hUo isOpen_Ioi
    have hwW:w∈W:=⟨hwU,hk⟩
    have hD:DifferentiableOn ℂ (fun z=>χ (ζ*φ z)) W:=
      hχ.comp ((hφ.mono (show W ⊆ U from fun _ hz=>hz.1)).const_mul ζ) (fun z hz=>by
        change 1<‖ζ*φ z‖
        rw[norm_mul,hζ,one_mul]
        exact hφm hz.1)
    refine ⟨W,hWo,hwW,?_⟩
    filter_upwards[eventually_ge_atTop k] with n hn
    apply hD.congr
    intro z hz
    change B n (C.symm z)=χ (ζ*φ z)
    rw[hBExact k n hn _ (hCinv hz.1) hz.2,C.apply_symm_apply]
  obtain ⟨δ,hδ,_⟩:=GeneralMultibrot.ActualUniformGRPrincipal.actual_affine_K_one (a:=1) one_ne_zero 0
  have hIdQC:IsQCAnalytic (Homeomorph.refl ℂ) δ:=by simpa using! hδ
  obtain ⟨F,«λ»,hLambdaArg,hAff,hCoreF,hOF⟩:=actual_model_tower_affine_limit hd hy hC hIdQC
    hHybrid (Eventually.of_forall fun _ _=>differentiableAt_id) hK hB hBK hId hBU
    (O:=O) (fun _ hz=>hz.1) hOn (fun n z hz=>hBOut n z hz.1 hz.2) hExterior
  have hZero:(0:ℂ)∈K₀:=(mem_multibrotSet_iff_zero_mem_filled d y).1 hy
  have hY:y∈K₀:=by
    have h:criticalIter d y 0∈K₀:=by
      change (0:ℂ) ∈ (criticalIter d y)⁻¹'filledJuliaSet d y
      rw [preimage_filledJuliaSet hd y]
      exact hZero
    simpa[criticalIter,zero_pow (by omega:d≠0)] using h
  have hF0:F 0=0:=by simpa[hC0] using hCoreF 0 hZero
  have hFy:F y=y:=by simpa[hCy] using hCoreF y hY
  have hLambdaArg1:«λ»=1:=by
    rw[hAff y,hF0,add_zero] at hFy
    apply mul_right_cancel₀ hy0
    rw[hFy,one_mul]
  obtain ⟨x,hx⟩:=hOn
  have hFx:B 0 x=C x:=by
    have he:=hOF x hx
    rw[hAff,hLambdaArg1,one_mul,hF0,add_zero] at he
    exact he.symm
  have hPhiNE:φ (C x)≠0:=norm_pos_iff.1 (zero_lt_one.trans (hφm (hCm hx.1)))
  have he : φ (B 0 x)=G 0 (φ x):=hBφ 0 x hx.1
  rw[hFx,show G 0 (φ x)=ζ*φ (C (χ (φ x))) from hOut _ _ hx.2,hL x hx.1] at he
  apply mul_right_cancel₀ hPhiNE
  rw[←he,one_mul]
end GeneralMultibrot.ActualPrimitiveExteriorDeckElimination
