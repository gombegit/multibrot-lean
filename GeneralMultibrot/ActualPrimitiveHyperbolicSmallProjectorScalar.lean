/- Actual local fixed-label projector fixes the full nearby
same-multiplier leaf. The output cap is selected once before any
contradictory sequence. A finite actual multiplier-label subsequence,
positive collar and base alignment give the genuine idempotence
contradiction. -/
module
public import GeneralMultibrot.ActualPrimitiveNoncenterFixedMultiplierLeaf
public import GeneralMultibrot.ActualPrimitiveUniformFixedMultiplierCap
public import GeneralMultibrot.ActualPrimitiveFixedMultiplierLimitOnCap
public import GeneralMultibrot.ActualPrimitiveFixedModelProjectorZeros
public import GeneralMultibrot.ActualPrimitiveJointSelection
public import Mathlib.Order.Filter.Finite
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveFixedModelProjectorZeros GeneralMultibrot.ActualPrimitiveJointSelection
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualPrimitiveUniformFixedMultiplierCap GeneralMultibrot.ActualPrimitiveFixedMultiplierLimitOnCap
open GeneralMultibrot.ActualPrimitiveWeakGreenTrap
open GeneralMultibrot.ActualPrimitiveNoncenterFixedMultiplierLeaf
namespace GeneralMultibrot.ActualPrimitiveHyperbolicSmallProjectorScalar
set_option autoImplicit false
set_option maxHeartbeats 6500000

theorem actual_hyperbolic_multiplier_scalar_fixes_small_projector
    {d p:ℕ}(hd:2≤d)(hp:0<p)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)
    (q₀:Tan d X)(L:Frame d (fn q₀))(hUX:closure L.U⊆X)
    (hCrit0:fn q₀ 0≠0)
    {y «λ»:ℂ}(hy:y∈multibrotSet d)(hAtt:‖«λ»‖<1)
    (mu:Tan d X→ℂ)
    {Δ ξ:ℝ}(hΔ:1≤Δ)(hξ:0<ξ)
    (hSamples:∀ᶠ q in 𝓝 q₀,
      ∃K:Frame d (fn q),K.U⊆L.U∧K.V⊆L.V∧(0:ℂ)∈fill K∧
        ∃a:ℂ,a∈multibrotSet d∧
          (∃w:ℂ,PeriodicPointOfPeriod d a w p∧cycleMultiplier d a w p=mu q)∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
          J ''fill K=filledJuliaSet d a∧
          (∀ᵐ z:ℂ,z∈fill K→DifferentiableAt ℂ J z)∧
          (∀z,greenPotential d a (J z)<ξ→z∈K.U∧J (fn q z)=criticalIter d a (J z)))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHM:H ''fill L=filledJuliaSet d y)
    {N:Set ℂ}(hN:IsOpen N)(hKN:fill L⊆N)
    (hHConj:∀z∈N,H (fn q₀ z)=criticalIter d y (H z))
    (hHAE:∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ H z):
    ∃E>0,∀{a' a h b c e e₀:ℝ},0<a'→a'<a→a<c/(d:ℝ)→
      b<c→c/(d:ℝ)<e₀→e₀<e→e₀<b→e≤E→
      EqOn (fn q₀) (RigidityGlobalTransfer.conjugateIter d y H.symm) X→
      ∀{χ:ℂ→ℝ},(∀z,matedGreen d y H.symm z≤a'→χ z=0)→
      (∀z,matedGreen d y H.symm z∈Icc a b→χ z=1)→
      (∀z,c≤matedGreen d y H.symm z→χ z=0)→
      ∀P:Projection d y H.symm X q₀ a' a h b c e χ,
      ∀ᶠ q in 𝓝 q₀,mu q-«λ»=0→P.proj q=tanRestrict P.sub q:=by
  have hFixedSamples:∀ᶠ q in 𝓝 q₀,mu q=«λ»→
      ∃K:Frame d (fn q),K.U⊆L.U∧K.V⊆L.V∧(0:ℂ)∈fill K∧
        ∃a:ℂ,a∈multibrotSet d∧
          (∃w:ℂ,PeriodicPointOfPeriod d a w p∧cycleMultiplier d a w p=«λ»)∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
          J ''fill K=filledJuliaSet d a∧
          (∀ᵐ z:ℂ,z∈fill K→DifferentiableAt ℂ J z)∧
          (∀z,greenPotential d a (J z)<ξ→z∈K.U∧J (fn q z)=criticalIter d a (J z)):=by
    filter_upwards[hSamples] with q hq he
    rwa [he] at hq
  obtain ⟨E,hE,hP⟩:=actual_noncenter_projector_fixes_multiplier_leaf hd hp hX hX0 q₀ L hUX hCrit0
    hy hAtt mu hΔ hξ hFixedSamples hH hH0 hHM hN hKN hHConj hHAE
  refine ⟨E,hE,?_⟩
  intro a' a h b c e e₀ ha' haa hac hbc hce₀ he₀e he₀b heE hBase χ hLow hPlateau hHigh P
  filter_upwards[hP ha' haa hac hbc hce₀ he₀e he₀b heE hBase hLow hPlateau hHigh P] with q hq he
  exact hq (sub_eq_zero.1 he)
end GeneralMultibrot.ActualPrimitiveHyperbolicSmallProjectorScalar
