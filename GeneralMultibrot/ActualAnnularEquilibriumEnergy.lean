/- Genuine normalized harmonic equilibrium cutoff in the actual
canonical annular coordinate. Exact Jacobian cancellation gives
a Dirichlet energy bound inversely proportional to physical modulus.
The smoothing function's absolute derivative bound is universal. -/
module
public import GeneralMultibrot.ActualAnalyticRingLevel
public import GeneralMultibrot.CanonicalIdealRectangle
public import GeneralMultibrot.ActualCompactGradientStokes
public import GeneralMultibrot.TauCeti.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal ComplexConjugate ContDiff
namespace GeneralMultibrot.ActualAnnularEquilibriumEnergy
open GeneralMultibrot.CanonicalGauss
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.UnboundedCuspTheory (lintegral_image_holo)
open GeneralMultibrot.CanonicalIdeal (strip_vol)
set_option maxHeartbeats 4000000

/-- The exact marked height is genuinely smooth in the ring, by
the actual holomorphic local section of its strip chart. -/
theorem marked_height_smooth {U K:Set ℂ}{C:RingCoordinates U K}
    (M:MarkedRingHeight C){z:ℂ}(hz:z∈U\K):ContDiffAt ℝ ∞ M.u z:=by
  obtain ⟨w,hw,rfl⟩:=C.chart.af.surj z hz
  have ha:=C.chart.af.diff.analyticAt ((isOpen_S C.h).mem_nhds hw)
  have hs:=ha.hasStrictDerivAt
  have hn:=C.chart.af.deriv_ne w hw
  let L:=hs.localInverse C.P _ w hn
  have hL:AnalyticAt ℂ L (C.P w):=ha.analyticAt_localInverse hn
  have hL0:L (C.P w)=w:=(hs.hasStrictFDerivAt_equiv hn).eventually_left_inverse.self_of_nhds
  have hLP:∀ᶠ y in 𝓝 (C.P w),C.P (L y)=y:=(hs.hasStrictFDerivAt_equiv hn).eventually_right_inverse
  have hLS:∀ᶠ y in 𝓝 (C.P w),L y∈S C.h:=by
    have H:ContinuousAt L (C.P w):=hL.continuousAt
    exact H (hL0.symm ▸ (isOpen_S C.h).mem_nhds hw)
  have hEq:M.u=ᶠ[𝓝 (C.P w)] fun y=>(L y).im/C.h:=by
    filter_upwards [hLP,hLS] with y hy hYS
    calc M.u y=M.u (C.P (L y)):=congrArg M.u hy.symm
         _=(L y).im/C.h:=M.strip _ hYS
  have hLc:ContDiffAt ℂ ∞ L (C.P w):=hL.contDiffAt
  have hLr:ContDiffAt ℝ ∞ L (C.P w):=hLc.restrict_scalars ℝ
  have hC:ContDiffAt ℝ ∞ (fun y=>(L y).im/C.h) (C.P w):=
    ((Complex.imCLM.contDiff.contDiffAt.comp _ hLr)).div_const _
  exact hC.congr_of_eventuallyEq hEq

theorem W_height_strip {U K:Set ℂ}{C:RingCoordinates U K}(M:MarkedRingHeight C)
    {w:ℂ}(hw:w∈S C.h):W M.u (C.P w)*deriv C.P w=-I/(C.h:ℂ):=by
  have hdiff:HasDerivAt C.P (deriv C.P w) w:=
    (C.chart.af.diff.differentiableAt ((isOpen_S C.h).mem_nhds hw)).hasDerivAt
  have hEq:(fun y=>M.u (C.P y))=ᶠ[𝓝 w] fun y=>y.im/C.h:=by
    filter_upwards [(isOpen_S C.h).mem_nhds hw] with y hy using M.strip y hy
  have hEqW:=W_congr hEq
  rw [W_comp hdiff ((marked_height_smooth M (C.chart.af.maps hw)).differentiableAt (by simp))] at hEqW
  rw [hEqW]
  have H:(fun y:ℂ=>y.im/C.h)=fun y=>(((-I)/(C.h:ℂ))*y).re:=by
    funext y
    rw [show -I/(C.h:ℂ)*y=(-I*y)/(C.h:ℂ) by ring,Complex.div_ofReal_re]
    simp [Complex.mul_re]
  rw [H,W_re ((hasDerivAt_id' w).const_mul (-I/(C.h:ℂ)))]
  simp

def smoothCut {U K:Set ℂ}{C:RingCoordinates U K}(M:MarkedRingHeight C)(z:ℂ):ℝ:=
  Real.smoothTransition (3-4*M.u z)

theorem smoothCut_range {U K:Set ℂ}{C:RingCoordinates U K}(M:MarkedRingHeight C)(z:ℂ):
    0≤smoothCut M z∧smoothCut M z≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem smoothCut_one {U K:Set ℂ}{C:RingCoordinates U K}(M:MarkedRingHeight C)
    {z:ℂ}(hz:M.u z≤1/2):smoothCut M z=1:=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem smoothCut_zero {U K:Set ℂ}{C:RingCoordinates U K}(M:MarkedRingHeight C)
    {z:ℂ}(hz:3/4≤M.u z):smoothCut M z=0:=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem smoothCut_contDiff {U K:Set ℂ}{C:RingCoordinates U K}(M:MarkedRingHeight C):
    ContDiff ℝ 1 (smoothCut M):=by
  refine contDiff_iff_contDiffAt.2 fun z=>?_
  by_cases hz:z∈U\K
  · exact Real.smoothTransition.contDiff.contDiffAt.comp z
      (contDiffAt_const.sub (contDiffAt_const.mul ((marked_height_smooth M hz).of_le (by simp))))
  · by_cases hK:z∈K
    · have he:smoothCut M=ᶠ[𝓝 z] fun _=>1:=by
        have hh:M.u z<1/2:=by rw [M.low z hK];norm_num
        filter_upwards [M.cont.continuousAt.eventually_lt_const hh] with y hy using smoothCut_one M hy.le
      exact contDiffAt_const.congr_of_eventuallyEq he
    · have hU:z∉U:=fun h=>hz ⟨h,hK⟩
      have he:smoothCut M=ᶠ[𝓝 z] fun _=>0:=by
        have hh:3/4<M.u z:=by rw [M.high z hU];norm_num
        filter_upwards [M.cont.continuousAt.eventually_const_lt hh] with y hy using smoothCut_zero M hy.le
      exact contDiffAt_const.congr_of_eventuallyEq he

theorem smoothCut_support {U K:Set ℂ}{C:RingCoordinates U K}(M:MarkedRingHeight C):
    tsupport (smoothCut M)⊆{z:ℂ|M.u z≤3/4}:=by
  apply closure_minimal _ (isClosed_le M.cont continuous_const)
  intro z hz
  change M.u z≤3/4
  by_contra! H
  exact hz (smoothCut_zero M H.le)

theorem smoothCut_support_inside {U K:Set ℂ}{C:RingCoordinates U K}(M:MarkedRingHeight C):
    tsupport (smoothCut M)⊆U:=by
  intro z hz
  by_contra hn
  have H:=smoothCut_support M hz
  change M.u z≤3/4 at H
  rw [M.high z hn] at H
  norm_num at H

theorem smoothCut_compact {U K:Set ℂ}{C:RingCoordinates U K}(M:MarkedRingHeight C)
    (hUb:Bornology.IsBounded U):HasCompactSupport (smoothCut M):=
  hUb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) ((smoothCut_support_inside M).trans subset_closure)

theorem W_smoothCut_zero {U K:Set ℂ}{C:RingCoordinates U K}(M:MarkedRingHeight C)
    {z:ℂ}(hz:z∉U\K):W (smoothCut M) z=0:=by
  by_cases hK:z∈K
  · have he:smoothCut M=ᶠ[𝓝 z] fun _=>1:=by
      have hh:M.u z<1/2:=by rw [M.low z hK];norm_num
      filter_upwards [M.cont.continuousAt.eventually_lt_const hh] with y hy using smoothCut_one M hy.le
    rw [W_congr he,W_const]
  · have hU:z∉U:=fun h=>hz ⟨h,hK⟩
    have he:smoothCut M=ᶠ[𝓝 z] fun _=>0:=by
      have hh:3/4<M.u z:=by rw [M.high z hU];norm_num
      filter_upwards [M.cont.continuousAt.eventually_const_lt hh] with y hy using smoothCut_zero M hy.le
    rw [W_congr he,W_const]

theorem W_smoothCut_strip {U K:Set ℂ}{C:RingCoordinates U K}(M:MarkedRingHeight C)
    {L:ℝ}(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {w:ℂ}(hw:w∈S C.h):
    ‖W (smoothCut M) (C.P w)‖*‖deriv C.P w‖≤4*L/C.h:=by
  let z:=C.P w
  have hz:z∈U\K:=C.chart.af.maps hw
  have hh:=C.chart.af.h_pos
  have hK:HasDerivAt (fun x:ℝ=>Real.smoothTransition (3-4*x))
      (deriv Real.smoothTransition (3-4*M.u z)*(-4)) (M.u z):=by
    have hi:HasDerivAt (fun x:ℝ=>3-4*x) (-4) (M.u z):=by
      convert ((hasDerivAt_id' (M.u z)).const_mul 4).const_sub 3 using 1 <;> ring
    have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
    exact ((hs.differentiable (by simp) _).hasDerivAt.comp _ hi)
  have hW:W (smoothCut M) z=
      ((deriv Real.smoothTransition (3-4*M.u z)*(-4):ℝ):ℂ)*W M.u z:=
    W_real ((marked_height_smooth M hz).differentiableAt (by simp)) hK
  rw [←norm_mul,hW,mul_assoc,W_height_strip M hw,norm_mul]
  simp only [norm_div,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hh.le,norm_mul]
  have hB:‖(deriv Real.smoothTransition (3-4*M.u z):ℝ)‖≤L:=hL _
  rw [show ‖(4:ℝ)‖=4 by norm_num]
  calc
    _≤L*4*(1/C.h):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by norm_num)) (by positivity)
    _=_:=by ring

def fundamental (h:ℝ):Set ℂ:=Ico (0:ℝ) 1 ×ℂ Ioo 0 h

theorem fundamental_meas (h:ℝ):MeasurableSet (fundamental h):=
  (measurableSet_Ico.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ioo.preimage Complex.continuous_im.measurable)

theorem fundamental_subset (h:ℝ):fundamental h⊆S h:=fun _ hz=>hz.2

theorem fundamental_image {U K:Set ℂ}(C:RingCoordinates U K):
    C.P '' fundamental C.h=U\K:=by
  refine (show C.P '' fundamental C.h⊆U\K from by
    rintro _ ⟨w,hw,rfl⟩
    exact C.chart.af.maps (fundamental_subset _ hw)).antisymm ?_
  intro z hz
  obtain ⟨w,hw,rfl⟩:=C.chart.af.surj z hz
  let n:ℤ:=-⌊w.re⌋
  have hRep:w.re+(n:ℝ)∈Ico 0 1:=by
    dsimp [n]
    have hLow:=Int.floor_le w.re
    have hHigh:=Int.lt_floor_add_one w.re
    push_cast
    constructor <;> linarith
  have hIm:w.im∈Ioo 0 C.h:=hw
  have hIm':(w+(n:ℂ)).im∈Ioo 0 C.h:=by simpa only [Complex.add_im,Complex.intCast_im,add_zero] using hIm
  refine ⟨w+(n:ℂ),⟨by simpa using hRep,hIm'⟩,C.chart.af.per hw n⟩

theorem fundamental_inj {U K:Set ℂ}(C:RingCoordinates U K):InjOn C.P (fundamental C.h):=by
  intro z hz w hw he
  obtain ⟨n,hn⟩:=C.fibers z hz.2 w hw.2 he
  have H:w.re=z.re+(n:ℝ):=by simpa using congrArg Complex.re hn
  have h1:(-1:ℤ)<n:=by exact_mod_cast (show (-1:ℝ)<(n:ℝ) by linarith [hz.1.1,hz.1.2,hw.1.1,hw.1.2])
  have h2:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith [hz.1.1,hz.1.2,hw.1.1,hw.1.2])
  have hn0:n=0:=by omega
  simpa [hn0] using hn.symm

/-- Actual Euclidean Dirichlet energy of the smooth harmonic cutoff;
the annular fundamental chart cancels the holomorphic Jacobian. -/
theorem actual_annular_cut_energy {U K:Set ℂ}{C:RingCoordinates U K}
    (M:MarkedRingHeight C) {L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    (∫⁻z,ENNReal.ofReal (‖W (smoothCut M) z‖^2))≤ENNReal.ofReal (16*L^2/C.h):=by
  have hS:Function.support (fun z=>ENNReal.ofReal (‖W (smoothCut M) z‖^2))⊆U\K:=by
    intro z hz
    by_contra hn
    exact hz (by simp [W_smoothCut_zero M hn])
  rw [←setLIntegral_eq_of_support_subset hS,←fundamental_image C,
    lintegral_image_holo (fundamental_meas C.h)
      (fun w hw=>C.chart.af.diff.differentiableAt ((isOpen_S C.h).mem_nhds (fundamental_subset _ hw)))
      (fundamental_inj C)]
  have hh:=C.chart.af.h_pos
  calc
    _≤∫⁻w in fundamental C.h,ENNReal.ofReal ((4*L/C.h)^2):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (fundamental_meas C.h)] with w hw
      rw [←ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [←mul_pow,mul_comm]
      exact pow_le_pow_left₀ (by positivity) (W_smoothCut_strip M hL (fundamental_subset _ hw)) 2
    _=ENNReal.ofReal ((4*L/C.h)^2)*ENNReal.ofReal C.h:=by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      have hv:volume (fundamental C.h)=ENNReal.ofReal C.h:=by
        rw [fundamental,strip_vol measurableSet_Ico,Real.volume_Ico]
        simp
      rw [hv]
    _=ENNReal.ofReal (16*L^2/C.h):=by
      rw [←ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp [hh.ne'] <;> ring

end GeneralMultibrot.ActualAnnularEquilibriumEnergy
