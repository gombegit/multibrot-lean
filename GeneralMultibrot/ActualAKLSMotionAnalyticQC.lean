/- The actual Slodkowski motion's time maps are genuine analytic QC in
the precise Beltrami/Sobolev sense used in the global pullback.  Bridge
the already checked Bers--Royden and metric line regularity to the
vendored analytic definition, not a new regularity hypothesis. -/
module
public import GeneralMultibrot.ActualMotionBersDifferential
public import GeneralMultibrot.ActualParameterRingRigidity
public import GeneralMultibrot.RigidityMRMT

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped ENNReal ComplexConjugate
open GeneralMultibrot.Slod GeneralMultibrot.ActualMetricQCCore
open GeneralMultibrot.ActualParameterRingRigidity
namespace GeneralMultibrot.ActualAKLSMotionAnalyticQC
set_option maxHeartbeats 3500000

theorem actual_global_metric_horizontal_AC {f:ℂ→ℂ}{K:ℝ}(h:MQc univ f K):
    ∀ᵐ y:ℝ,∀ a b:ℝ,AbsolutelyContinuousOnInterval (fun x:ℝ=>f ⟨x,y⟩) a b:=by
  have hN(n:ℕ):∀ᵐ y:ℝ,|y|≤(n:ℝ)+1→
      AbsolutelyContinuousOnInterval (fun x=>f (ln y x)) (-((n:ℝ)+1)) ((n:ℝ)+1):=by
    simpa only [zero_re,zero_im,sub_zero,zero_sub,zero_add] using
      h.ac_line (z₀:=0) (s:=(n:ℝ)+1) (by positivity) (subset_univ _)
  filter_upwards [ae_all_iff.2 hN] with y hy
  intro a b
  obtain ⟨n,hn⟩:=exists_nat_gt (max |y| (max |a| |b|))
  have hY:|y|≤(n:ℝ)+1:=by
    have :=le_max_left |y| (max |a| |b|)
    linarith
  have ha:|a|≤(n:ℝ)+1:=by
    have :=(le_max_left |a| |b|).trans (le_max_right |y| (max |a| |b|))
    linarith
  have hb:|b|≤(n:ℝ)+1:=by
    have :=(le_max_right |a| |b|).trans (le_max_right |y| (max |a| |b|))
    linarith
  refine ((hy n hY).mono (uIcc_subset_uIcc ?_ ?_)).congr ?_
  · rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]:(-((n:ℝ)+1))≤(n:ℝ)+1)]
    exact abs_le.1 ha
  · rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]:(-((n:ℝ)+1))≤(n:ℝ)+1)]
    exact abs_le.1 hb
  · intro x hx
    change f (ln y x)=f ⟨x,y⟩
    apply congrArg f
    apply Complex.ext <;> simp [ln]

theorem actual_global_metric_vertical_AC {f:ℂ→ℂ}{K:ℝ}(h:MQc univ f K):
    ∀ᵐ x:ℝ,∀ a b:ℝ,AbsolutelyContinuousOnInterval (fun y:ℝ=>f ⟨x,y⟩) a b:=by
  have hN(n:ℕ):∀ᵐ x:ℝ,|x|≤(n:ℝ)+1→
      AbsolutelyContinuousOnInterval (fun y:ℝ=>f (x+y*I)) (-((n:ℝ)+1)) ((n:ℝ)+1):=by
    simpa only [zero_re,zero_im,sub_zero,zero_sub,zero_add] using
      vline h (z₀:=0) (s:=(n:ℝ)+1) (by positivity) (subset_univ _)
  filter_upwards [ae_all_iff.2 hN] with x hx
  intro a b
  obtain ⟨n,hn⟩:=exists_nat_gt (max |x| (max |a| |b|))
  have hX:|x|≤(n:ℝ)+1:=by
    have :=le_max_left |x| (max |a| |b|)
    linarith
  have ha:|a|≤(n:ℝ)+1:=by
    have :=(le_max_left |a| |b|).trans (le_max_right |x| (max |a| |b|))
    linarith
  have hb:|b|≤(n:ℝ)+1:=by
    have :=(le_max_right |a| |b|).trans (le_max_right |x| (max |a| |b|))
    linarith
  refine ((hx n hX).mono (uIcc_subset_uIcc ?_ ?_)).congr ?_
  · rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]:(-((n:ℝ)+1))≤(n:ℝ)+1)]
    exact abs_le.1 ha
  · rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]:(-((n:ℝ)+1))≤(n:ℝ)+1)]
    exact abs_le.1 hb
  · intro y hy
    change f ((x:ℂ)+y*I)=f ⟨x,y⟩
    apply congrArg f
    apply Complex.ext <;> simp

theorem actual_global_metric_sobolev {f:ℂ→ℂ}{K:ℝ}(h:MQc univ f K)
    (hf:IsHomeomorph f)(hDet:∀ᵐ z:ℂ,0<(fderiv ℝ f z).det):
    NoWanderingDomains.MemW12loc f:=by
  let T:=max K 1
  have hDiff:∀ᵐ z:ℂ,DifferentiableAt ℝ f z:=h.ae_diff.mono (fun z hz=>hz trivial)
  have hDil:∀ᵐ z:ℂ,‖fderiv ℝ f z‖^2≤T*(fderiv ℝ f z).det:=by
    filter_upwards [hDiff,hDet] with z hz hdz
    have he:=sq_norm_le_det h (mem_univ z) hz
    rw [abs_of_pos hdz] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdz.le)
  have hT:0<T:=zero_lt_one.trans_le (le_max_right _ _)
  have hX:=NoWanderingDomains.memLpLocOn_inverse_partial_of_dilatation hT hf hDiff hDet hDil (1:ℂ)
  have hY:=NoWanderingDomains.memLpLocOn_inverse_partial_of_dilatation hT hf hDiff hDet hDil I
  have hLI {g:ℂ→ℂ}(hg:NoWanderingDomains.MemLpLocOn g (2:ℝ≥0∞) univ):LocallyIntegrable g:=by
    rw [MeasureTheory.locallyIntegrable_iff]
    intro C hC
    have he:MemLp g (2:ℝ≥0∞) (volume.restrict C):=hg C (subset_univ _) hC
    have :IsFiniteMeasure (volume.restrict C):=⟨by rw [Measure.restrict_apply_univ];exact hC.measure_lt_top⟩
    exact (he.mono_exponent (by norm_num)).integrable (le_refl 1)
  have hGrad:=NoWanderingDomains.hasWeakGradient_of_aeSliceAC hf.continuous hDiff
    (hLI hX) (hLI hY) (actual_global_metric_horizontal_AC h) (actual_global_metric_vertical_AC h)
  have hfL2:NoWanderingDomains.MemLpLocOn f (2:ℝ≥0∞) univ:=by
    intro C _ hC
    have :IsFiniteMeasure (volume.restrict C):=⟨by rw [Measure.restrict_apply_univ];exact hC.measure_lt_top⟩
    obtain ⟨B,hB⟩:=hC.exists_bound_of_continuousOn hf.continuous.continuousOn
    have hbound:∀ᵐ z ∂volume.restrict C,‖f z‖≤B:=by
      rw [ae_restrict_iff' hC.measurableSet]
      exact ae_of_all _ hB
    exact (memLp_top_of_bound hf.continuous.aestronglyMeasurable B hbound).mono_exponent le_top
  exact ⟨hfL2,_,_,hGrad,hX,hY⟩

/-- Actual full holomorphic-motion time map in the analytic QC
formalization, with the quantitative Bers--Royden Beltrami norm. -/
theorem actual_slod_motion_analytic_QC (M:Motion){s:ℂ}(hs:‖s‖<1):
    ∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (M.H s) b∧b.normInf≤‖s‖:=by
  let m:ℂ→ℂ→ℂ:=fun u=>M.H u
  have hm:IsMot univ m:=⟨fun z _=>M.start z,fun z _=>M.hol z,
    fun t _=>(M.H t).injective.injOn⟩
  let hS:=GeneralMultibrot.ElementarySchottkyConsequences.schottky
  have hsB:s∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 hs
  obtain ⟨K,hK⟩:=GeneralMultibrot.ActualMotionBersDifferential.mqc hS hm hsB
  let f:ℂ→ℂ:=M.H s
  have hf:IsHomeomorph f:=(M.H s).isHomeomorph
  have hBR:=GeneralMultibrot.ActualMotionBersDifferential.bers_royden hS hm
    (fun t _=>(M.H t).surjective)
  have hGood:∀ᵐ z:ℂ,(fderiv ℝ f z).det>0∧
      NoWanderingDomains.dz f z≠0∧‖NoWanderingDomains.dzbar f z‖≤‖s‖*‖NoWanderingDomains.dz f z‖:=by
    filter_upwards [hBR] with z hz
    obtain ⟨α,β,_,_,_,_,hzs⟩:=hz
    obtain ⟨hα,hβ,hD⟩:=hzs s hsB
    have hdf:fderiv ℝ f z=GeneralMultibrot.ActualMotionBersDifferential.wir (α s) (β s):=hD.fderiv
    have hdz:NoWanderingDomains.dz f z=α s:=by
      rw [NoWanderingDomains.dz,hdf]
      simp only [GeneralMultibrot.ActualMotionBersDifferential.wir_apply,map_one,Complex.conj_I,mul_one]
      linear_combination (-((α s-β s)/2))*I_mul_I
    have hdzbar:NoWanderingDomains.dzbar f z=β s:=by
      rw [NoWanderingDomains.dzbar,hdf]
      simp only [GeneralMultibrot.ActualMotionBersDifferential.wir_apply,map_one,Complex.conj_I,mul_one]
      linear_combination ((α s-β s)/2)*I_mul_I
    have hlt:‖β s‖<‖α s‖:=hβ.trans_lt (by
      have :=norm_pos_iff.2 hα
      nlinarith)
    refine ⟨?_,hdz.symm ▸ hα,by rw [hdz,hdzbar];exact hβ⟩
    rw [hdf,GeneralMultibrot.ActualMotionBersDifferential.det_wir]
    nlinarith [norm_nonneg (β s),norm_pos_iff.2 hα]
  let μ:ℂ→ℂ:=fun z=>NoWanderingDomains.dzbar f z/NoWanderingDomains.dz f z
  have hμ:Measurable μ:=GeneralMultibrot.RigidityBeltrami.measurable_beltrami f
  have hb:∀ᵐ z:ℂ,‖μ z‖≤‖s‖:=by
    filter_upwards [hGood] with z hz
    change ‖NoWanderingDomains.dzbar f z/NoWanderingDomains.dz f z‖≤‖s‖
    rw [norm_div,div_le_iff₀ (norm_pos_iff.2 hz.2.1)]
    exact hz.2.2
  obtain ⟨b,hbμ⟩:=GeneralMultibrot.RigidityMRMT.exists_beltramiCoeff hμ hs hb
  have hDet:=hGood.mono (fun z hz=>hz.1)
  have hW:=actual_global_metric_sobolev hK hf hDet
  have hEq:∀ᵐ z:ℂ,NoWanderingDomains.dzbar f z=b.μ z*NoWanderingDomains.dz f z:=by
    filter_upwards [hGood] with z hz
    rw [hbμ]
    exact (div_mul_cancel₀ _ hz.2.1).symm
  refine ⟨b,⟨⟨hf,hDet⟩,hW,hEq⟩,?_⟩
  have he:eLpNormEssSup b.μ volume≤ENNReal.ofReal ‖s‖:=by
    rw [hbμ];exact eLpNormEssSup_le_of_ae_bound hb
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans (ENNReal.toReal_ofReal (norm_nonneg _)).le

end GeneralMultibrot.ActualAKLSMotionAnalyticQC
