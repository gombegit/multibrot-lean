/- Start from the genuine mated normalized reference on a positive
physical Green collar. Construct its proper frame, analytic fixed
multiplier scalar, uniform genuinely connected nearby hybrid
samples, and an arbitrarily small canonical fixed-label projector
seed. No independent sample frame or rank theorem is presumed. -/
module
public import GeneralMultibrot.ActualPrimitiveSingleFrameBounds
public import GeneralMultibrot.ActualPrimitiveMatedNoncenterOrbitData
public import GeneralMultibrot.ActualPrimitiveFixedMultiplierAnyCommon
public import GeneralMultibrot.ActualPrimitiveUniformAttractingHybridSamples
public import GeneralMultibrot.ActualPrimitiveHyperbolicSmallProjectorScalar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedTanProperFrame
open GeneralMultibrot.ActualPrimitiveMatedNoncenterOrbitData
open GeneralMultibrot.ActualPrimitiveSingleFrameBounds
open GeneralMultibrot.ActualPrimitiveFixedMultiplierAnyCommon
open GeneralMultibrot.ActualPrimitiveUniformAttractingHybridSamples
open GeneralMultibrot.ActualPrimitiveHyperbolicSmallProjectorScalar
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.RigidityGlobalTransfer
namespace GeneralMultibrot.ActualPrimitiveActualAttractingCanonicalSeedFull
set_option autoImplicit false
set_option maxHeartbeats 5500000

theorem actual_attracting_canonical_scalar_seed_full
    {d:ℕ}(hd:2≤d){y w:ℂ}(hy:y∈multibrotSet d)(hy0:y≠0)
    (hw:criticalIter d y w=w)(hw0:w≠0)
    (hAtt:‖(d:ℂ)*w^(d-1)‖<1)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHAE:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)
    (q₀:Tan d X)(hConj:EqOn (fn q₀) (conjugateIter d y H) X)
    {t:ℝ}(ht:0<t)(hCap:{z:ℂ|matedGreen d y H z<t}⊆X):
    ∃ξ μ:Tan d X→ℂ,AnalyticAt ℂ ξ q₀∧ξ q₀=H w∧
      (∀ᶠ q in 𝓝 q₀,fn q (ξ q)=ξ q∧ξ q∈X)∧
      (∀q,μ q=deriv (fn q) (ξ q))∧
      AnalyticAt ℂ μ q₀∧μ q₀=(d:ℂ)*w^(d-1)∧
      (∀{Z:Set ℂ},Bornology.IsBounded Z→∀hXZ:X⊆Z,
        (fderiv ℂ μ q₀).comp (tanRestrict hXZ)≠0)∧
      ∃E>0,∀{a' a h b c e e₀:ℝ},0<a'→a'<a→a<c/(d:ℝ)→
        b<c→c/(d:ℝ)<e₀→e₀<e→e₀<b→e≤E→
        ∀{χ:ℂ→ℝ},(∀z,matedGreen d y H z≤a'→χ z=0)→
        (∀z,matedGreen d y H z∈Icc a b→χ z=1)→
        (∀z,c≤matedGreen d y H z→χ z=0)→
        ∀P:Projection d y H X q₀ a' a h b c e χ,
        ∀ᶠ q in 𝓝 q₀,μ q-(d:ℂ)*w^(d-1)=0→P.proj q=tanRestrict P.sub q:=by
  let r:=t/(2*(d:ℝ))
  have hr:0<r:=by dsimp[r];positivity
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hdr:(d:ℝ)*r<t:=by dsimp[r];field_simp;linarith
  have hCapR:{z:ℂ|matedGreen d y H z≤(d:ℝ)*r}⊆X:=fun z hz=>hCap (hz.trans_lt hdr)
  obtain ⟨L,hU,hV,hUX,hFill,hZero⟩:=actual_mated_tan_proper_frame hd hy H hH0 hX hX0 q₀ hr hCapR hConj
  obtain ⟨ρ,σ,b,M,hρ,hσ,hσ1,hρσ,hb,hM,hBound,hSource,hTarget⟩:=
    actual_single_frame_bounds (by omega:0<d) L
  have hp:ExactPeriodicPoint d y w 1:=⟨by omega,Function.minimalPeriod_eq_one_iff_isFixedPt.2 hw⟩
  have hMulAtt:‖cycleMultiplier d y w 1‖<1:=by simpa using hAtt
  have hMul0:cycleMultiplier d y w 1≠0:=by
    rw[cycleMultiplier_one]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hw0)
  obtain ⟨N,hCritical,hCrit0,hOrb,hFix,hD,hb0,hDistinct,hReg,hProd,hAttract⟩:=
    actual_mated_noncenter_orbit_data hd hy hy0 hp hMulAtt hMul0 hX hX0 q₀ L hUX hH hH0 hFill.symm hHAE hConj
  have hOrbX:H w∈X:=hUX (subset_closure (by simpa using hOrb 0 (by omega)))
  have hF:fn q₀ (H w)=H w:=by simpa using hFix
  have hD':HasDerivAt (fn q₀) (cycleMultiplier d y w 1) (H w):=by simpa using hD
  have hAt':‖deriv (fn q₀) (H w)‖<1:=hD'.deriv.symm ▸ hMulAtt
  obtain ⟨ξ,μ,hξ,hξ0,hξFix,hμ,hμAn,hμ0,hTrans⟩:=
    actual_fixed_multiplier_any_common (by omega:0<d) hX hX0 hXb q₀ hOrbX hb0 hF hAt'
  have hμBase:μ q₀=(d:ℂ)*w^(d-1):=by rw[hμ0,hD'.deriv,cycleMultiplier_one]
  obtain ⟨Δ,hΔ,hSamples⟩:=actual_uniform_nearby_attracting_hybrid_samples hd hρ hσ hσ1 hρσ hb hM
  have hμProd:∀q,μ q=∏i∈Finset.range (1:ℕ),deriv (fn q) ((fn q)^[i] (ξ q)):=by
    intro q
    simpa using hμ q
  have hs:=hSamples (p:=1) (N:=N) (by omega:0<1) hX hX0 q₀ L hUX hCritical
    hBound hSource hTarget hOrb hFix hD hMulAtt hMul0 hAttract ξ hξ.continuousAt hξ0
    (hξFix.mono fun q hq=>by simpa using hq.1) μ hμProd
  have hS:∀ᶠ q in 𝓝 q₀,
      ∃K:Frame d (fn q),K.U⊆L.U∧K.V⊆L.V∧(0:ℂ)∈fill K∧
        ∃a:ℂ,a∈multibrotSet d∧
          (∃z:ℂ,PeriodicPointOfPeriod d a z 1∧cycleMultiplier d a z 1=μ q)∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
          J ''fill K=filledJuliaSet d a∧
          (∀ᵐ z:ℂ,z∈fill K→DifferentiableAt ℂ J z)∧
          (∀z,greenPotential d a (J z)<1/(d:ℝ)→z∈K.U∧J (fn q z)=criticalIter d a (J z)) :=by
    filter_upwards[hs] with q hq
    obtain ⟨K,hKU,hKV,hK0,hInterior,hRest⟩:=hq
    exact ⟨K,hKU,hKV,hK0,hRest⟩
  obtain ⟨γ,hI,hIAE⟩:=actual_inverse_hybrid_AE_full_core hH hFill.symm hHAE
  have hI0:H.symm 0=0:=by rw[←hH0,H.symm_apply_apply,hH0]
  have hIMap:H.symm ''fill L=filledJuliaSet d y:=by
    rw[hFill,image_image]
    simp only[Function.comp_def,Homeomorph.symm_apply_apply,image_id']
  have hIC:∀z∈X,H.symm (fn q₀ z)=criticalIter d y (H.symm z):=by
    intro z hz
    rw[hConj hz]
    simp[conjugateIter]
  obtain ⟨E,hE,hP⟩:=actual_hyperbolic_multiplier_scalar_fixes_small_projector hd
    (p:=1) (by omega:0<1) hX hX0 q₀ L hUX hCrit0 hy hAtt μ hΔ
    (by positivity:0<1/(d:ℝ)) hS hI hI0 hIMap hX
    ((fill_sub_source L).trans (subset_closure.trans hUX)) hIC hIAE
  rw[Homeomorph.symm_symm] at hP
  refine ⟨ξ,μ,hξ,hξ0,hξFix,hμ,hμAn,hμBase,hTrans,E,hE,?_⟩
  intro a' a h b c e e₀ ha' haa hac hbc hce₀ he₀e he₀b heE χ hLow hPlateau hHigh P
  exact hP ha' haa hac hbc hce₀ he₀e he₀b heE hConj hLow hPlateau hHigh P

end GeneralMultibrot.ActualPrimitiveActualAttractingCanonicalSeedFull
