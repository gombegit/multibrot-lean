/- A finite union of genuine relative-radius disk balls carries a
physical metric charging every path that meets one of the small
balls and later exits its expanded ball. The energy is bounded
by a universal constant times the actual number of centers. -/
module
public import GeneralMultibrot.ActualDiskLoopLocalMetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal Classical
namespace GeneralMultibrot.ActualDiskUnionMetric
open GeneralMultibrot.UnboundedCuspTheory (lam lam_nonneg)
open GeneralMultibrot.ActualDiskPunctureCurvature (D lam_disk)
open GeneralMultibrot.ActualDiskLoopLocalMetric
set_option maxHeartbeats 3000000

def unionBalls {N:ℕ}(z:Fin N→ℂ):Set ℂ:=⋃i,outerBall (z i)
def realMetric {N:ℕ}(z:Fin N→ℂ)(L:ℝ):ℂ→ℝ:=
  (unionBalls z).indicator (fun w=>8*L*lam D w)
def metric {N:ℕ}(z:Fin N→ℂ)(L:ℝ)(w:ℂ):ℝ≥0∞:=
  ENNReal.ofReal (realMetric z L w)

theorem unionBalls_compact {N:ℕ}(z:Fin N→ℂ):IsCompact (unionBalls z):=
  isCompact_iUnion fun i=>isCompact_closedBall _ _

theorem unionBalls_sub {N:ℕ}{z:Fin N→ℂ}(hz:∀i,z i∈D):unionBalls z⊆D:=by
  intro w hw
  obtain ⟨i,hi⟩:=mem_iUnion.1 hw
  exact outerBall_disk (hz i) hi

theorem lam_disk_cont {K:Set ℂ}(hK:K⊆D):ContinuousOn (lam D) K:=by
  have he:EqOn (lam D) (fun w=>2/(1-‖w‖^2)) K:=fun w hw=>lam_disk (hK hw)
  have hN:∀w∈K,1-‖w‖^2≠0:=by
    intro w hw
    have H:=mem_ball_zero_iff.1 (hK hw)
    exact ne_of_gt (by nlinarith [norm_nonneg w])
  exact (continuousOn_const.div (continuousOn_const.sub (continuous_norm.continuousOn.pow 2)) hN).congr he

theorem realMetric_meas {N:ℕ}{z:Fin N→ℂ}(hz:∀i,z i∈D)(L:ℝ):Measurable (realMetric z L):=by
  have hCont:ContinuousOn (fun w=>8*L*lam D w) (unionBalls z):=continuousOn_const.mul (lam_disk_cont (unionBalls_sub hz))
  have he:realMetric z L=(unionBalls z).piecewise (fun w=>8*L*lam D w) (fun _=>0):=by
    funext w
    by_cases hw:w∈unionBalls z <;> simp [realMetric,hw]
  rw [he]
  exact hCont.measurable_piecewise continuousOn_const (unionBalls_compact z).isClosed.measurableSet

theorem realMetric_nonneg {N:ℕ}(z:Fin N→ℂ){L:ℝ}(hL:0≤L)(w:ℂ):0≤realMetric z L w:=by
  by_cases hw:w∈unionBalls z
  · rw [realMetric,indicator_of_mem hw];positivity [lam_nonneg D w]
  · rw [realMetric,indicator_of_notMem hw]

theorem realMetric_le {N:ℕ}(z:Fin N→ℂ){L:ℝ}(hL:0≤L)(w:ℂ):realMetric z L w≤8*L*lam D w:=by
  by_cases hw:w∈unionBalls z
  · rw [realMetric,indicator_of_mem hw]
  · rw [realMetric,indicator_of_notMem hw];positivity [lam_nonneg D w]

theorem localMetric_le {N:ℕ}(z:Fin N→ℂ){L:ℝ}(hL:0≤L)(i:Fin N)(w:ℂ):
    (outerBall (z i)).indicator (fun u=>8*L*lam D u) w≤realMetric z L w:=by
  by_cases hw:w∈outerBall (z i)
  · have hu:w∈unionBalls z:=mem_iUnion.2 ⟨i,hw⟩
    rw [indicator_of_mem hw,realMetric,indicator_of_mem hu]
  · rw [indicator_of_notMem hw]
    exact realMetric_nonneg z hL w

theorem metric_meas {N:ℕ}{z:Fin N→ℂ}(hz:∀i,z i∈D)(L:ℝ):Measurable (metric z L):=
  ENNReal.continuous_ofReal.measurable.comp (realMetric_meas hz L)

/-- The genuine Euclidean energy of the physical metric (density of
hyperbolic length on the union) is at most 256πL²N. -/
theorem metric_area {N:ℕ}{z:Fin N→ℂ}(hz:∀i,z i∈D){L:ℝ}(hL:0≤L):
    (∫⁻w,(metric z L w)^2)≤ENNReal.ofReal (256*Real.pi*L^2*(N:ℝ)):=by
  let K:=unionBalls z
  have hK:MeasurableSet K:=(unionBalls_compact z).isClosed.measurableSet
  have he:∀w,(metric z L w)^2=K.indicator (fun w=>ENNReal.ofReal ((8*L)^2)*ENNReal.ofReal (lam D w^2)) w:=by
    intro w
    by_cases hw:w∈K
    · have hw':w∈unionBalls z:=hw
      simp only [metric,realMetric,indicator_of_mem hw',indicator_of_mem hw]
      rw [←ENNReal.ofReal_pow (by positivity [lam_nonneg D w]),mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    · have hw':w∉unionBalls z:=hw
      simp [metric,realMetric,hw,hw']
  simp_rw [he]
  rw [lintegral_indicator hK,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hArea:(∫⁻w in K,ENNReal.ofReal (lam D w^2))≤(N:ℝ≥0∞)*ENNReal.ofReal (4*Real.pi):=by
    refine (lintegral_iUnion_le (fun i=>outerBall (z i)) _).trans ?_
    rw [tsum_fintype]
    calc
      _≤∑_i:Fin N,ENNReal.ofReal (4*Real.pi):=Finset.sum_le_sum (fun i hi=>outerBall_area (hz i))
      _=_:=by simp
  refine (mul_le_mul_of_nonneg_left hArea bot_le).trans_eq ?_
  rw [←ENNReal.ofReal_natCast N,←ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

/-- Exact charge of one genuine smooth disk path segment meeting
a small ball and then leaving the corresponding expanded ball. -/
theorem actual_disk_metric_segment {N:ℕ}{z:Fin N→ℂ}(hz:∀i,z i∈D)
    {L:ℝ}(hL:0≤L)(hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {γ:ℝ→ℂ}{a b:ℝ}(hab:a<b)
    (hγ:MapsTo γ (Icc a b) D)(hc:ContinuousOn γ (Icc a b))
    (hd:DifferentiableOn ℝ γ (Ioo a b))(hD:ContinuousOn (deriv γ) (Icc a b))
    (i:Fin N)(h0:γ a∈innerBall (z i))(h1:γ b∉outerBall (z i)):
    1≤∫⁻t in Ioc a b,metric z L (γ t)*‖deriv γ t‖ₑ:=by
  let p:ℝ→ℝ:=fun t=>realMetric z L (γ t)*‖deriv γ t‖
  have hp:∀t,0≤p t:=fun t=>mul_nonneg (realMetric_nonneg z hL _) (norm_nonneg _)
  let f:ℝ→ℝ:=fun t=>collarBump (z i) (γ t)
  have hf:ContinuousOn f (Icc a b):=by
    dsimp [f,collarBump]
    have hsC : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
    exact hsC.continuous.comp_continuousOn
      ((((continuousOn_const.mul ((hc.sub continuousOn_const).norm.pow 2)).div_const _).sub continuousOn_const).div_const _)
  have hBound:ContinuousOn (fun t:ℝ=>8*L*lam D (γ t)*‖deriv γ t‖) (Icc a b):=
    (continuousOn_const.mul ((lam_disk_cont (subset_rfl:D⊆D)).comp hc hγ)).mul hD.norm
  have hInt0:IntervalIntegrable (fun t:ℝ=>8*L*lam D (γ t)*‖deriv γ t‖) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab.le]
  have hpMeas:AEMeasurable p (volume.restrict (Ioc a b)):=
    ((realMetric_meas hz L).comp_aemeasurable ((hc.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc)).mul
      (measurable_deriv γ).norm.aemeasurable
  have hInt:IntervalIntegrable p volume a b:=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hInt0).mono' hpMeas.aestronglyMeasurable ?_
    exact ae_of_all _ (fun t=>by
      change ‖p t‖≤_
      rw [Real.norm_of_nonneg (hp t)]
      exact mul_le_mul_of_nonneg_right (realMetric_le z hL _) (norm_nonneg _))
  have hDer(t:ℝ)(ht:t∈Ioo a b):DifferentiableAt ℝ f t∧‖deriv f t‖≤p t:=by
    have hg:HasDerivAt γ (deriv γ t) t:=(hd.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have H:=collarBump_deriv_bound hg (hz i) (hγ (Ioo_subset_Icc_self ht)) hL hψ
    exact ⟨H.1.differentiableAt,H.2.trans (mul_le_mul_of_nonneg_right (localMetric_le z hL i _) (norm_nonneg _))⟩
  have hCharge:‖f b-f a‖≤∫ t in a..b,p t:=
    norm_sub_le_integral_of_norm_deriv_le_of_le hab.le hf
      (fun t ht=>(hDer t ht).1.differentiableWithinAt) (ae_of_all _ fun t ht=>(hDer t ht).2) hInt
  rw [show f a=0 from collarBump_zero (hz i) h0,show f b=1 from collarBump_one (hz i) h1,
    sub_zero,norm_one,intervalIntegral.integral_of_le hab.le] at hCharge
  have hLInt:=ENNReal.ofReal_le_ofReal hCharge
  norm_num only [ENNReal.ofReal_one] at hLInt
  have hEq(t:ℝ):ENNReal.ofReal (p t)=metric z L (γ t)*‖deriv γ t‖ₑ:=by
    dsimp [p,metric]
    rw [ENNReal.ofReal_mul (realMetric_nonneg z hL _),ofReal_norm]
  simp_rw [←hEq]
  rwa [ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hInt)
      (ae_of_all _ hp)] at hLInt

end GeneralMultibrot.ActualDiskUnionMetric
