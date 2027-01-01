/- A genuine corrected hybrid limit and prescribed projector chart
on the SAME actual normalized filled core yield a true global
model centralizer. The possibly nonhybrid raw compact limit is
used only to supply exterior joint convergence, never to infer
AE conformality or exact interior equality. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
public import GeneralMultibrot.ActualPrimitiveWeakGreenTrap
public import GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualPrimitiveWeakGreenTrap
open GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
namespace GeneralMultibrot.ActualPrimitiveCorrectedCoreCentralizer
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_corrected_same_core_centralizer {d:ℕ}(hd:2≤d)
    {y:ℂ}(hy:y∈multibrotSet d){K N₁ N₂:Set ℂ}
    (hN₁:IsOpen N₁)(hN₂:IsOpen N₂)(hK₁:K⊆N₁)(hK₂:K⊆N₂)
    {F:ℂ→ℂ}{H₁ H₂:ℂ≃ₜℂ}{β₁ β₂:BeltramiCoeff}
    (hH₁:IsQCAnalytic H₁ β₁)(hH₂:IsQCAnalytic H₂ β₂)
    (h10:H₁ 0=0)(h20:H₂ 0=0)
    (hMap₁:H₁ ''K=filledJuliaSet d y)(hMap₂:H₂ ''filledJuliaSet d y=K)
    (hConj₁:∀z∈N₁,H₁ (F z)=criticalIter d y (H₁ z))
    (hConj₂:∀z,H₂ z∈N₂→F (H₂ z)=H₂ (criticalIter d y z))
    (hAE₁:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ H₁ z)
    (hAE₂:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₂ z):
    ∃C:ℂ≃ₜℂ,∃γ:BeltramiCoeff,∃η>0,
      IsQCAnalytic C γ∧C 0=0∧C ''filledJuliaSet d y=filledJuliaSet d y∧
      (∀z,H₁.symm (C z)=H₂ z)∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ C z)∧
      (∀z,greenPotential d y z<η→criticalIter d y (C z)=C (criticalIter d y z)):=by
  let C:=H₂.trans H₁
  obtain ⟨γ,hC⟩:=qc_comp hH₁ hH₂
  have hC':IsQCAnalytic C γ:=hC
  have hC0:C 0=0:=by change H₁ (H₂ 0)=0;rw[h20,h10]
  have hCM:C ''filledJuliaSet d y=filledJuliaSet d y:=by
    change (H₁∘H₂) ''filledJuliaSet d y=_
    rw[Set.image_comp,hMap₂,hMap₁]
  have hCH(z:ℂ):H₁.symm (C z)=H₂ z:=H₁.symm_apply_apply _
  have hCAE:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ C z:=by
    filter_upwards[hAE₂,actual_qc_ae_pull hH₂ hAE₁] with z hz hw hK
    exact (hw (hMap₂ ▸ mem_image_of_mem _ hK)).comp z (hz hK)
  let O:=H₂⁻¹'(N₁∩N₂)
  have hO:IsOpen O:=(hN₁.inter hN₂).preimage H₂.continuous
  have hKO:filledJuliaSet d y⊆O:=by
    intro z hz
    have hK:H₂ z∈K:=hMap₂ ▸ mem_image_of_mem _ hz
    exact ⟨hK₁ hK,hK₂ hK⟩
  have hRefl:(Homeomorph.refl ℂ) ''filledJuliaSet d y=filledJuliaSet d y:=by simp
  obtain ⟨η,hη,hRoom⟩:=actual_green_small_closed_cap hd (Homeomorph.refl ℂ) hRefl hO hKO
  refine ⟨C,γ,η,hη,hC',hC0,hCM,hCH,hCAE,?_⟩
  intro z hz
  have hzO:z∈O:=hRoom hz.le
  change criticalIter d y (H₁ (H₂ z))=H₁ (H₂ (criticalIter d y z))
  rw[←hConj₁ _ hzO.1,hConj₂ z hzO.2]
end GeneralMultibrot.ActualPrimitiveCorrectedCoreCentralizer
