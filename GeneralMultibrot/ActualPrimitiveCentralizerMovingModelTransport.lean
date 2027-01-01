/- The previously constructed uniform round tower transports to
ANY other connected unicritical model. A genuine QC compact
limit is identity throughout its filled set, agrees with the
same exterior centralizer germ, and commutes with the actual
polynomial throughout a fixed Green collar. -/
module
public import GeneralMultibrot.ActualPrimitiveCentralizerZeroTwistTower
public import GeneralMultibrot.ActualPrimitiveHybridExteriorAffine
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveExteriorTowerStabilization
open GeneralMultibrot.ActualPrimitiveExteriorDeckElimination
open GeneralMultibrot.ActualPrimitiveModelZeroTwistTower
open GeneralMultibrot.ActualPrimitiveHybridExteriorAffine
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualAKLSLocalQCGlobal (normInf_bound_of_K_le)
open GeneralMultibrot.ActualUniformGRTubingQC (K_le_of_normInf)
open GeneralMultibrot.RigidityBeltrami (differentiableAt_complex_of_dzbar_zero dzbar_eq_zero_of_differentiableAt_complex)
namespace GeneralMultibrot.ActualPrimitiveCentralizerMovingModelTransport
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_centralizer_tower_transport
    {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)
    {A:ℂ→ℂ}(hA:ContinuousOn A {w:ℂ|1<‖w‖})
    (hAm:∀w,1<‖w‖→1<‖A w‖)
    {G:ℕ→ℂ≃ₜℂ}{β:ℕ→BeltramiCoeff}{K ell t ρ:ℝ}(hK:1≤K)
    (hell:1<ell)(hlt:ell<t)(hρ:1<ρ)
    (hG:∀n,IsQCAnalytic (G n) (β n))(hGK:∀n,(β n).K≤K)
    (hInner:∀n w,‖w‖^(d^n)<ρ→G n w=w)
    (hOut:∀n w,ell<‖w‖→G n w=A w)
    (hPow:∀n w,‖w‖≤t→(G (n+1) w)^d=G n (w^d))
    (hAPow:∀w,1<‖w‖→‖w‖≤t→A (w^d)=(A w)^d):
    ∃B:ℂ≃ₜℂ,∃γ:BeltramiCoeff,IsQCAnalytic B γ∧γ.K≤K∧
      EqOn B id (filledJuliaSet d a)∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ B z)∧
      (∀z∉filledJuliaSet d a,B z=globalChi d hd a (A (globalPhi d hd a z)))∧
      ∀z,Real.exp (greenPotential d a z)≤t→criticalIter d a (B z)=B (criticalIter d a z):=by
  let F:=filledJuliaSet d a
  let φ:=globalPhi d hd a
  let χ:=globalChi d hd a
  have hDom(z:ℂ)(hz:z∉F):(a,z)∈dynamicalDomain d:=by
    change greenPotential d a 0<greenPotential d a z
    rw[greenPotential_zero_of_mem hd ha]
    exact greenPotential_pos_of_not_mem_filled hd hz
  have hNorm(z:ℂ)(hz:z∉F):‖φ z‖=Real.exp (greenPotential d a z):=
    (globalChart d hd).phi_norm (a,z) (hDom z hz)
  have hφout(z:ℂ)(hz:z∉F):1<‖φ z‖:=by
    rw[hNorm z hz]
    exact Real.one_lt_exp_iff.mpr (greenPotential_pos_of_not_mem_filled hd hz)
  have hRound(w:ℂ)(hw:1<‖w‖):(a,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d a 0)<‖w‖
    rwa[greenPotential_zero_of_mem hd ha,Real.exp_zero]
  have hχOut(w:ℂ)(hw:1<‖w‖):χ w∉F:=by
    have hh:χ w∈{z:ℂ|greenPotential d a 0<greenPotential d a z}:=
      (globalChart d hd).chi_maps (a,w) (hRound w hw)
    rwa[actual_domain_eq_basin d hd ha] at hh
  have hBack(z:ℂ)(hz:z∉F):χ (φ z)=z:=(globalChart d hd).chi_phi (a,z) (hDom z hz)
  have hχφ(w:ℂ)(hw:1<‖w‖):φ (χ w)=w:=(globalChart d hd).phi_chi (a,w) (hRound w hw)
  obtain ⟨B,γ,hB,hBK,hId,hBφ,hBU,hBOut,hBPow,hBInner⟩:=
    actual_model_zero_twist_tower hd ha hG hGK hρ hInner hPow
      (fun n w hw=>(hOut n w hw).trans (hOut 0 w hw).symm)
  have hGeo(n:ℕ):IsQCGeometric (B n) K:=
    isQCGeometric_of_isQCAnalytic hK (normInf_bound_of_K_le hK (hBK n)) (hB n)
  let w:ℂ:=((ell+1:ℝ):ℂ)
  have hw:ell<‖w‖:=by
    dsimp[w];rw[Complex.norm_real,Real.norm_of_nonneg (by linarith)];linarith
  let x:=χ w
  have hx:x∉F:=hχOut _ (hell.trans hw)
  have h0:(0:ℂ)∈F:=(mem_multibrotSet_iff_zero_mem_filled d a).1 ha
  have hx0:x≠0:=fun he=>hx (he.symm ▸ h0)
  have hBx0:B 0 x≠0:=fun he=>hx0 ((B 0).injective (he.trans (hId 0 h0).symm))
  obtain ⟨ψ,H,hψ,hH,hLim⟩:=exists_subseq_tendstoLocallyUniformly_isQCGeometric hGeo
    hx0.symm hBx0.symm (fun n=>hId n h0)
    (fun n=>hBOut n x hx (by change ell<‖φ (χ w)‖;rw[hχφ _ (hell.trans hw)];exact hw))
  let E:=hH.2.1.isHomeomorph.homeomorph H
  have hE:(E:ℂ→ℂ)=H:=funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨κ,hκN,hκ⟩:=isQCAnalytic_of_isQCGeometric hH.1 hH
  have hEK:κ.K≤K:=K_le_of_normInf hK hκN
  have hEQ:IsQCAnalytic E κ:=hE.symm ▸ hκ
  have hj:∀z,Joint (fun n=>B (ψ n)) E z:=
    (actual_joint_iff_local E.continuous).1 (by rwa[hE])
  have hEid:EqOn E id F:=by
    intro z hz
    exact tendsto_nhds_unique_of_eventuallyEq (hj z).pt tendsto_const_nhds
      (Eventually.of_forall fun n=>hId (ψ n) hz)
  have hExt:∀z∉F,E z=χ (A (φ z)):=by
    intro z hz
    obtain ⟨k,hk,hStable⟩:=actual_exterior_tower_eventual hd hA
      (fun w hw=>norm_pos_iff.1 (zero_lt_one.trans (hAm w hw))) hell hlt hOut hPow hAPow (hφout z hz)
    have he:∀ᶠ n in atTop,B (ψ n) z=χ (A (φ z)):=by
      filter_upwards[hψ.tendsto_atTop.eventually (eventually_ge_atTop k)] with n hn
      have hBz:B (ψ n) z∈Fᶜ:=(show B (ψ n) '' Fᶜ=Fᶜ from hBU _) ▸ mem_image_of_mem (B (ψ n)) hz
      rw[←hBack _ hBz,show φ (B (ψ n) z)=G (ψ n) (φ z) from hBφ _ z hz,hStable _ hn _ (hφout z hz) hk]
    exact tendsto_nhds_unique_of_eventuallyEq (hj z).pt tendsto_const_nhds he
  have hEDer:=actual_fill_derivative_agree_ae (isClosed_filledJuliaSet hd a).measurableSet
    hEid hEQ.ae_differentiableAt (Eventually.of_forall fun _=>differentiableAt_id)
  have hAE:∀ᵐ z:ℂ,z∈F→DifferentiableAt ℂ E z:=by
    filter_upwards[hEDer,hEQ.ae_differentiableAt] with z hz hf hF
    apply differentiableAt_complex_of_dzbar_zero hf
    unfold RigidityBeltrami.dzbar
    rw[hz hF]
    exact dzbar_eq_zero_of_differentiableAt_complex (differentiableAt_id (𝕜:=ℂ))
  refine ⟨E,κ,hEQ,hEK,hEid,hAE,hExt,?_⟩
  intro z hz
  by_cases hF:z∈F
  · have hfz:criticalIter d a z∈F:=by
      change z ∈ (criticalIter d a)⁻¹'filledJuliaSet d a
      rw [preimage_filledJuliaSet hd a];exact hF
    rw[hEid hF,hEid hfz]
    rfl
  · have hConj(w:ℂ)(hw:w∉F):φ (criticalIter d a w)=(φ w)^d:=(globalChart d hd).conjugacy (a,w) (hDom w hw)
    have hFz:criticalIter d a z∉F:=by
      intro he;exact hF (by change z∈filledJuliaSet d a;rw[←preimage_filledJuliaSet hd a];exact he)
    have hEz:E z∉F:=by rw[hExt z hF];exact hχOut _ (hAm _ (hφout z hF))
    have hFE:criticalIter d a (E z)∉F:=by
      intro he;exact hEz (by change E z∈filledJuliaSet d a;rw[←preimage_filledJuliaSet hd a];exact he)
    have hEF:E (criticalIter d a z)∉F:=by rw[hExt _ hFz];exact hχOut _ (hAm _ (hφout _ hFz))
    apply (show InjOn φ Fᶜ from fun x hx y hy he=>(hBack x hx).symm.trans ((congrArg χ he).trans (hBack y hy))) hFE hEF
    rw[hConj _ hEz,hExt z hF,
      hχφ _ (hAm _ (hφout z hF)),hExt _ hFz,hχφ _ (hAm _ (hφout _ hFz)),
      hConj _ hF,hAPow _ (hφout z hF) (by rwa[hNorm z hF])]
end GeneralMultibrot.ActualPrimitiveCentralizerMovingModelTransport
