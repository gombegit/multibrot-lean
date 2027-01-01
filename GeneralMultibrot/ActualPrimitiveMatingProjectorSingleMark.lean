/- The true comparison of variable-target projector output and
actual mating removes only the finite normalized (d−1)-rotation.
Use the SAME actual nonzero model mark and the jointly convergent
charts, not arbitrary orientation choices. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingProjectorHighComparison
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatingProjectorHighComparison
open GeneralMultibrot.ActualPrimitiveSameModelExteriorPullbackAffine
open GeneralMultibrot.ActualPrimitiveExteriorAffineProductIdentity
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveMatingProjectorSingleMark
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- One mark within the fixed finite rotation isolation disk suffices.
No claim that the full two charts converge jointly at every fixed nearby q. -/
theorem actual_mating_projector_single_mark
    {d:ℕ}(hd:2≤d):
    ∃ε>0,∀{a:ℂ},a∈multibrotSet d→∀{R J:ℂ≃ₜℂ}{βR βJ:BeltramiCoeff},
      IsQCAnalytic R βR→IsQCAnalytic J βJ→
      R 0=0→J 0=0→
      (∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ R z)→
      (∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ J z)→
      ∀{s h:ℝ},s<h→
      DifferentiableOn ℂ (conjugateIter d a R) (R '' {z|greenPotential d a z<h})→
      DifferentiableOn ℂ (conjugateIter d a J) (J '' {z|greenPotential d a z<h})→
      DifferentiableOn ℂ (R.symm.trans J) (R '' {z|s<greenPotential d a z})→
      Nrm d (conjugateIter d a R)→Nrm d (conjugateIter d a J)→
      ∀{mark:ℂ},mark≠0→‖J mark/R mark-1‖<ε→R=J:=by
  obtain ⟨ε,hε,hIso⟩:=actual_root_rotation_isolated hd
  refine ⟨ε,hε,?_⟩
  intro a ha R J βR βJ hR hJ hR0 hJ0 hRhy hJhy s h hsh hRhol hJhol hExt hNR hNJ mark hm hNear
  obtain ⟨«λ»,hLambdaArg,hAff⟩:=actual_same_model_normalized_exterior_rotation hd ha hR hJ
    hR0 hJ0 hRhy hJhy hsh hRhol hJhol hExt hNR hNJ
  have hMark:R mark≠0:=fun he=>hm (R.injective (he.trans hR0.symm))
  have he:=hAff (R mark)
  change J (R.symm (R mark))=«λ»*(R mark) at he
  rw[R.symm_apply_apply] at he
  rw[he,mul_div_cancel_right₀ _ hMark] at hNear
  have hOne:«λ»=1:=hIso _ hLambdaArg hNear
  ext z
  have he:=hAff (R z)
  change J (R.symm (R z))=«λ»*R z at he
  rw[R.symm_apply_apply,hOne,one_mul] at he
  exact he.symm
/-- One mark within the fixed finite rotation isolation disk suffices.
No claim that the full two charts converge jointly at every fixed nearby q. -/
theorem actual_mating_projector_single_mark_of_isolation
    {d:ℕ}(hd:2≤d){ε:ℝ}(hε:0<ε)
    (hIso:∀«λ»:ℂ,«λ»^(d-1)=1→‖«λ»-1‖<ε→«λ»=1):
    ∀{a:ℂ},a∈multibrotSet d→∀{R J:ℂ≃ₜℂ}{βR βJ:BeltramiCoeff},
      IsQCAnalytic R βR→IsQCAnalytic J βJ→
      R 0=0→J 0=0→
      (∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ R z)→
      (∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ J z)→
      ∀{s h:ℝ},s<h→
      DifferentiableOn ℂ (conjugateIter d a R) (R '' {z|greenPotential d a z<h})→
      DifferentiableOn ℂ (conjugateIter d a J) (J '' {z|greenPotential d a z<h})→
      DifferentiableOn ℂ (R.symm.trans J) (R '' {z|s<greenPotential d a z})→
      Nrm d (conjugateIter d a R)→Nrm d (conjugateIter d a J)→
      ∀{mark:ℂ},mark≠0→‖J mark/R mark-1‖<ε→R=J:=by
  intro a ha R J βR βJ hR hJ hR0 hJ0 hRhy hJhy s h hsh hRhol hJhol hExt hNR hNJ mark hm hNear
  obtain ⟨«λ»,hLambdaArg,hAff⟩:=actual_same_model_normalized_exterior_rotation hd ha hR hJ
    hR0 hJ0 hRhy hJhy hsh hRhol hJhol hExt hNR hNJ
  have hMark:R mark≠0:=fun he=>hm (R.injective (he.trans hR0.symm))
  have he:=hAff (R mark)
  change J (R.symm (R mark))=«λ»*(R mark) at he
  rw[R.symm_apply_apply] at he
  rw[he,mul_div_cancel_right₀ _ hMark] at hNear
  have hOne:«λ»=1:=hIso _ hLambdaArg hNear
  ext z
  have he:=hAff (R z)
  change J (R.symm (R z))=«λ»*R z at he
  rw[R.symm_apply_apply,hOne,one_mul] at he
  exact he.symm
end GeneralMultibrot.ActualPrimitiveMatingProjectorSingleMark
