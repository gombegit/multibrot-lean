/- Physical subarc length measured by a fixed ball density. The
subarc can be any genuine interior interval, endpoints included,
and the rest of the physical loop may leave the ball. -/
module
public import GeneralMultibrot.ActualEmbeddedRingHeightBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 1500000

theorem actual_local_weighted_subarc_length {γ γ':ℝ→ ℂ}
    (hγ:ContinuousOn γ (Icc (0:ℝ) 1))
    (hγ':ContinuousOn γ' (Icc (0:ℝ) 1))
    (hD:∀t∈Icc (0:ℝ) 1,HasDerivAt γ (γ' t) t)
    {a b L R:ℝ}(ha:0≤a)(hab:a≤b)(hb:b≤1)
    (hL:L≤dist (γ a) (γ b)){p:ℂ}
    (hBall:∀t∈Icc a b,γ t∈ball p R):
    ENNReal.ofReal L≤∫⁻t in Ico (0:ℝ) 1,
      (ball p R).indicator (fun _=>(1:ℝ≥0∞)) (γ t)*‖γ' t‖ₑ:=by
  have hSub:Icc a b⊆Icc (0:ℝ) 1:=Icc_subset_Icc ha hb
  have hSub':Ioo a b⊆Icc (0:ℝ) 1:=Ioo_subset_Icc_self.trans hSub
  have hInt:IntervalIntegrable (fun t=>‖γ' t‖) volume a b:=
    ((hγ'.mono hSub).norm).intervalIntegrable_of_Icc hab
  have hLen:=norm_sub_le_integral_of_norm_deriv_le_of_le hab (hγ.mono hSub)
    (fun t ht=>(hD t (hSub' ht)).differentiableAt.differentiableWithinAt)
    (Filter.Eventually.of_forall fun t ht=>by rw [(hD t (hSub' ht)).deriv]) hInt
  rw [←dist_eq_norm,dist_comm] at hLen
  have hO:ENNReal.ofReal L≤ENNReal.ofReal (∫t in a..b,‖γ' t‖):=ENNReal.ofReal_le_ofReal (hL.trans hLen)
  have he:ENNReal.ofReal (∫t in a..b,‖γ' t‖)=∫⁻t in Ioc a b,‖γ' t‖ₑ:=by
    rw [intervalIntegral.integral_of_le hab,ofReal_integral_eq_lintegral_ofReal hInt.1
      (Filter.Eventually.of_forall fun t=>norm_nonneg _)]
    congr 1
    funext t
    exact ofReal_norm _
  have hM:∫⁻t in Ioc a b,‖γ' t‖ₑ≤∫⁻t in Ioc a b,
      (ball p R).indicator (fun _=>(1:ℝ≥0∞)) (γ t)*‖γ' t‖ₑ:=by
    apply setLIntegral_mono' measurableSet_Ioc
    intro t ht
    rw [indicator_of_mem (hBall t ⟨ht.1.le,ht.2⟩),one_mul]
  have hM':∫⁻t in Ioc a b,(ball p R).indicator (fun _=>(1:ℝ≥0∞)) (γ t)*‖γ' t‖ₑ≤
    ∫⁻t in Ioc (0:ℝ) 1,(ball p R).indicator (fun _=>(1:ℝ≥0∞)) (γ t)*‖γ' t‖ₑ:=
      lintegral_mono_set (Ioc_subset_Ioc ha hb)
  have hI: (volume.restrict (Ioc (0:ℝ) 1))=volume.restrict (Ico (0:ℝ) 1):=
    Measure.restrict_congr_set (Ico_ae_eq_Ioc : Ico (0:ℝ) 1 =ᵐ[volume] Ioc 0 1).symm
  rw [he] at hO
  rw [hI] at hM'
  exact hO.trans (hM.trans hM')

end GeneralMultibrot.ActualCircleEnergySeparation
