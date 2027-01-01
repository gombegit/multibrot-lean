/- One actual corrected base hybrid centralizer supplies the
ENTIRE varying-model family, all with one QC bound and one
genuine positive Green commutation radius. The exterior formula
is fixed by the same round tower, whose deck is eliminated on
the actual nonzero base model. -/
module
public import GeneralMultibrot.ActualPrimitiveCentralizerMovingModelTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveCentralizerZeroTwistTower
open GeneralMultibrot.ActualPrimitiveCentralizerMovingModelTransport
open GeneralMultibrot.RigidityExteriorNormalization (globalChi_holomorphic)
namespace GeneralMultibrot.ActualPrimitiveMovingCentralizerProvider
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_moving_centralizer_provider
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)(hy0:y≠0)
    {C:ℂ≃ₜℂ}{βC:BeltramiCoeff}(hC:IsQCAnalytic C βC)
    (hC0:C 0=0)(hCore:C ''filledJuliaSet d y=filledJuliaSet d y)
    (hHybrid:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ C z)
    {η:ℝ}(hη:0<η)
    (hComm:∀z,greenPotential d y z<η→criticalIter d y (C z)=C (criticalIter d y z))
    {labels:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d):
    ∃t>1,∃K≥1,∃B:ℕ→ℂ≃ₜℂ,∃β:ℕ→BeltramiCoeff,
      (∀j,IsQCAnalytic (B j) (β j))∧(∀j,(β j).K≤K)∧
      (∀j,EqOn (B j) id (filledJuliaSet d (labels j)))∧
      (∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (B j) z)∧
      (∀j,∀z∉filledJuliaSet d (labels j),B j z=globalChi d hd (labels j)
        (globalPhi d hd y (C (globalChi d hd y (globalPhi d hd (labels j) z)))))∧
      ∀j z,Real.exp (greenPotential d (labels j) z)≤t→
        criticalIter d (labels j) (B j z)=B j (criticalIter d (labels j) z):=by
  let F:=filledJuliaSet d y
  let U:=Fᶜ
  let V:={w:ℂ|1<‖w‖}
  let φ:=globalPhi d hd y
  let χ:=globalChi d hd y
  let A:ℂ→ℂ:=fun w=>φ (C (χ w))
  have hDom(z:ℂ)(hz:z∈U):(y,z)∈dynamicalDomain d:=by
    change greenPotential d y 0<greenPotential d y z
    rw[greenPotential_zero_of_mem hd hy];exact greenPotential_pos_of_not_mem_filled hd hz
  have hRound(w:ℂ)(hw:w∈V):(y,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d y 0)<‖w‖
    rwa[greenPotential_zero_of_mem hd hy,Real.exp_zero]
  have hφ:DifferentiableOn ℂ φ U:=by
    change DifferentiableOn ℂ (globalPhi d hd y) (filledJuliaSet d y)ᶜ
    rw[←actual_domain_eq_basin d hd hy];exact differentiableOn_globalPhi d hd y
  have hχ:DifferentiableOn ℂ χ V:=globalChi_holomorphic d hd hy
  have hφm:MapsTo φ U V:=fun z hz=>by
    change 1<‖φ z‖
    have he : ‖φ z‖ = Real.exp (greenPotential d y z) := (globalChart d hd).phi_norm (y,z) (hDom z hz)
    rw[he,←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (greenPotential_pos_of_not_mem_filled hd hz)
  have hχm:MapsTo χ V U:=by
    intro w hw
    have hh:χ w∈{z:ℂ|greenPotential d y 0<greenPotential d y z}:=
      (globalChart d hd).chi_maps (y,w) (hRound w hw)
    rwa[actual_domain_eq_basin d hd hy] at hh
  have hCU:C '' U=U:=by change C ''Fᶜ=Fᶜ;rw[C.image_compl,hCore]
  have hCm:MapsTo C U U:=fun z hz=>hCU ▸ mem_image_of_mem C hz
  have hA:ContinuousOn A V:=hφ.continuousOn.comp
    (C.continuous.continuousOn.comp hχ.continuousOn hχm) (fun w hw=>hCm (hχm hw))
  have hAm:∀w,1<‖w‖→1<‖A w‖:=fun w hw=>hφm (hCm (hχm hw))
  obtain ⟨ell,t,ρ,G,γ,K,hK,hell,hlt,hρ,hG,hGK,hInner,hOut,hPow,hAPow⟩:=
    actual_centralizer_zero_twist_round_tower hd hy hy0 hC hC0 hCore hHybrid hη hComm
  choose B β hB hBK hId hBhy hFormula hBComm using fun j=>
    actual_centralizer_tower_transport hd (hl j) hA hAm hK hell hlt hρ hG hGK hInner hOut hPow hAPow
  exact ⟨t,hell.trans hlt,K,hK,B,β,hB,hBK,hId,hBhy,hFormula,hBComm⟩

end GeneralMultibrot.ActualPrimitiveMovingCentralizerProvider
