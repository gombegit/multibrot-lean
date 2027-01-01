/- The actual principal deformation is hybrid on the inserted
parameter's literal filled Julia set, not merely conformal on
the exterior collar. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedBanachProjector
public import GeneralMultibrot.RigidityMRMT
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains hiding dz dzbar
open GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.RigidityMRMT hiding dz dzbar
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
namespace GeneralMultibrot.ActualPrimitiveMatedProjectorHybrid
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_tower_stays_on_mated_filled {d:ℕ}(hd:2≤d)(a:ℂ)
    (R:ℂ≃ₜℂ){h:ℝ}(hh:0<h){α ν μ:ℂ→ℂ}
    (hT:Tower (conjugateIter d a R) {z|matedGreen d a R z<h} α ν μ):
    ∀w∈filledJuliaSet d a,μ (R w)=0:=by
  intro w hw
  apply hT.stay
  intro n
  change matedGreen d a R ((conjugateIter d a R)^[n] (R w))<h
  rw[matedGreen_iterate hd]
  simp only[matedGreen,R.symm_apply_apply,greenPotential_zero_of_mem_filled hd hw,mul_zero]
  exact hh

/-- Actual AE conformality on the original inserted model's filled
set follows from the first-exit stay convention and the fixed
reference R's hybrid property. Null sets are pulled back by the
actual quasiconformal inverse R⁻¹, not arbitrarily discarded. -/
theorem actual_mated_projector_hybrid {d:ℕ}(hd:2≤d)(a:ℂ)
    {R D:ℂ≃ₜℂ}{γ β:BeltramiCoeff}
    (hR:IsQCAnalytic R γ)(hD:IsQCAnalytic D β)
    (hHybrid:∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ R z)
    {h:ℝ}(hh:0<h){α ν:ℂ→ℂ}
    (hT:Tower (conjugateIter d a R) {z|matedGreen d a R z<h} α ν β.μ)
    {u:ℂ}(hu:u≠0):
    let H:ℂ→ℂ:=fun z=>u*(D (R z)-D (R 0))
    (∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ H z)∧
      H 0=0:=by
  dsimp only
  have hDgood:∀ᵐ z:ℂ,DifferentiableAt ℝ D (R z)∧
      dzbar D (R z)=β.μ (R z)*dz D (R z):=by
    have hAE:∀ᵐ w:ℂ,DifferentiableAt ℝ D w∧dzbar D w=β.μ w*dz D w:=
      (qc_good_differential hD).mono fun w hw=>⟨hw.1,hw.2.2.2.2⟩
    have hHome:hR.1.1.homeomorph (⇑R)=R:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
    obtain ⟨δ,hInv⟩:=hR.inverse_isQCAnalytic
    rw[hHome] at hInv
    rw[ae_iff] at hAE ⊢
    refine measure_mono_null ?_ (qc_image_null hInv _ hAE)
    intro z hz
    exact ⟨R z,hz,R.symm_apply_apply z⟩
  refine ⟨?_,by ring⟩
  filter_upwards[hDgood,hHybrid] with z hz hRz hzK
  have hβ:=actual_tower_stays_on_mated_filled hd a R hh hT z hzK
  have hdD:DifferentiableAt ℂ D (R z):=
    differentiableAt_complex_of_dzbar_zero hz.1 (by rw[hz.2,hβ,zero_mul])
  exact ((hdD.comp z (hRz hzK)).sub_const (D (R 0))).const_mul u
end GeneralMultibrot.ActualPrimitiveMatedProjectorHybrid
