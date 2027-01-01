/- Exact previously checked baseline proof with narrower direct QC/ACL imports and a distinct namespace. -/
/- Actual analytic QC sewing interface: absolute continuity on almost
every complete horizontal and vertical line plus the genuine local
Beltrami ratio imply the full Sobolev/Beltrami QC definition with the
same uniform K.  Local derivative energy is obtained from the
injective global map's area, not bounded by a number of pieces. -/
module
public import NoWanderingDomains.QC.LengthArea.ReverseLengthArea
public import NoWanderingDomains.QC.LengthArea.LengthAreaInverse
public import GeneralMultibrot.ActualAKLSLocalQCGlobal

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped ENNReal ComplexConjugate
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualAKLSLocalQCGlobal
open GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualPrimitiveNarrowSewingCore
set_option maxHeartbeats 4000000

/-- Exact global partial-energy bound from a genuine homeomorphism and
a.e. pointwise distortion, prior to any ACL or Sobolev assumption. -/
theorem actual_AE_derivative_energy {H:ℂ→ℂ}(hH:IsHomeomorph H)
    {K:ℝ}(hK:1≤K)
    (hAE:∀ᵐ z:ℂ,DifferentiableAt ℝ H z∧dz H z≠0∧
      ‖dzbar H z/dz H z‖≤(K-1)/(K+1)):
    (∀ᵐ z:ℂ,0<(fderiv ℝ H z).det)∧
      NoWanderingDomains.MemLpLocOn (fun z:ℂ=>fderiv ℝ H z 1) 2 univ∧
      NoWanderingDomains.MemLpLocOn (fun z:ℂ=>fderiv ℝ H z I) 2 univ:=by
  let k:ℝ:=(K-1)/(K+1)
  have hk0:0≤k:=div_nonneg (by linarith) (by linarith)
  have hk1:k<1:=(div_lt_one (by linarith:0<K+1)).2 (by linarith)
  have hDiff:=hAE.mono fun _ hz=>hz.1
  have hBoth:∀ᵐ z:ℂ,0<(fderiv ℝ H z).det∧
      ‖fderiv ℝ H z‖^2≤K*(fderiv ℝ H z).det:=by
    filter_upwards [hAE] with z hz
    let a:=‖dz H z‖
    let b:=‖dzbar H z‖
    have ha:0<a:=norm_pos_iff.2 hz.2.1
    have hb:0≤b:=norm_nonneg _
    have hBA:b≤k*a:=by
      have he:=hz.2.2
      rw [norm_div,div_le_iff₀ ha] at he
      exact he
    have hba:b<a:=hBA.trans_lt (by nlinarith)
    have hD:(fderiv ℝ H z).det=a^2-b^2:=NoWanderingDomains.det_fderiv_eq_wirtinger H z
    have hAB:a+b≤K*(a-b):=by
      have h:=hBA
      change b≤(K-1)/(K+1)*a at h
      rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith:0<K+1)] at h
      nlinarith
    have hOp:‖fderiv ℝ H z‖≤a+b:=by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
      intro v
      rw [fderiv_eq_wirtinger]
      calc ‖dz H z*v+dzbar H z*conj v‖≤‖dz H z*v‖+‖dzbar H z*conj v‖:=norm_add_le _ _
           _=(a+b)*‖v‖:=by rw [norm_mul,norm_mul,Complex.norm_conj,←add_mul]
    constructor
    · rw [hD];nlinarith
    · rw [hD]
      have hL:‖fderiv ℝ H z‖^2≤(a+b)^2:=by gcongr
      refine hL.trans ?_
      calc (a+b)^2=(a+b)*(a+b):=by ring
           _≤K*(a-b)*(a+b):=mul_le_mul_of_nonneg_right hAB (by positivity)
           _=K*(a^2-b^2):=by ring
  have hDet:=hBoth.mono fun _ hz=>hz.1
  have hDil:=hBoth.mono fun _ hz=>hz.2
  have hGX:=NoWanderingDomains.memLpLocOn_inverse_partial_of_dilatation (zero_lt_one.trans_le hK)
    hH hDiff hDet hDil (1:ℂ)
  have hGY:=NoWanderingDomains.memLpLocOn_inverse_partial_of_dilatation (zero_lt_one.trans_le hK)
    hH hDiff hDet hDil I
  exact ⟨hDet,hGX,hGY⟩

theorem actual_partial_locallyIntegrable {g:ℂ→ℂ}
    (hg:NoWanderingDomains.MemLpLocOn g (2:ℝ≥0∞) univ):LocallyIntegrable g:=by
  rw [MeasureTheory.locallyIntegrable_iff]
  intro C hC
  have he:MemLp g (2:ℝ≥0∞) (volume.restrict C):=hg C (subset_univ _) hC
  have :IsFiniteMeasure (volume.restrict C):=⟨by rw [Measure.restrict_apply_univ];exact hC.measure_lt_top⟩
  exact he.integrable (by norm_num)

theorem actual_qc_of_ACL_and_ratio {H:ℂ→ℂ}(hH:IsHomeomorph H)
    {K:ℝ}(hK:1≤K)
    (hAE:∀ᵐ z:ℂ,DifferentiableAt ℝ H z∧dz H z≠0∧
      ‖dzbar H z/dz H z‖≤(K-1)/(K+1))
    (hX:∀ᵐ y:ℝ,∀a b:ℝ,AbsolutelyContinuousOnInterval (fun x:ℝ=>H ⟨x,y⟩) a b)
    (hY:∀ᵐ x:ℝ,∀a b:ℝ,AbsolutelyContinuousOnInterval (fun y:ℝ=>H ⟨x,y⟩) a b):
    ∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic H β∧β.K≤K:=by
  let k:ℝ:=(K-1)/(K+1)
  have hk0:0≤k:=div_nonneg (by linarith) (by linarith)
  have hk1:k<1:=(div_lt_one (by linarith:0<K+1)).2 (by linarith)
  have hDiff:=hAE.mono fun _ hz=>hz.1
  obtain ⟨hDet,hGX,hGY⟩:=actual_AE_derivative_energy hH hK hAE
  have hGrad:=NoWanderingDomains.hasWeakGradient_of_aeSliceAC hH.continuous hDiff
    (actual_partial_locallyIntegrable hGX) (actual_partial_locallyIntegrable hGY) hX hY
  have hL2:NoWanderingDomains.MemLpLocOn H (2:ℝ≥0∞) univ:=by
    intro C _ hC
    have :IsFiniteMeasure (volume.restrict C):=⟨by rw [Measure.restrict_apply_univ];exact hC.measure_lt_top⟩
    obtain ⟨B,hB⟩:=hC.exists_bound_of_continuousOn hH.continuous.continuousOn
    have hbound:∀ᵐ z ∂volume.restrict C,‖H z‖≤B:=by
      rw [ae_restrict_iff' hC.measurableSet]
      exact ae_of_all _ hB
    exact (memLp_top_of_bound hH.continuous.aestronglyMeasurable B hbound).mono_exponent le_top
  have hW:NoWanderingDomains.MemW12loc H:=⟨hL2,_,_,hGrad,hGX,hGY⟩
  let μ:=beltrami H
  have hμ:Measurable μ:=measurable_beltrami H
  have hμK:∀ᵐ z:ℂ,‖μ z‖≤k:=hAE.mono fun _ hz=>hz.2.2
  obtain ⟨β,hβ⟩:=GeneralMultibrot.RigidityMRMT.exists_beltramiCoeff hμ hk1 hμK
  have hβK:β.K≤K:=K_le_of_normInf hK (normInf_le_of_ae hk0 (hβ.symm ▸ hμK))
  have hEq:∀ᵐ z:ℂ,NoWanderingDomains.dzbar H z=β.μ z*NoWanderingDomains.dz H z:=by
    filter_upwards [hAE] with z hz
    rw [hβ]
    change dzbar H z=(dzbar H z/dz H z)*dz H z
    exact (div_mul_cancel₀ _ hz.2.1).symm
  exact ⟨β,⟨⟨hH,hDet⟩,hW,hEq⟩,hβK⟩

end GeneralMultibrot.ActualPrimitiveNarrowSewingCore
