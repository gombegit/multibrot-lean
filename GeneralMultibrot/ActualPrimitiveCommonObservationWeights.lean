/- Explicit observation weights for the finite chart quotient
comparison. Every observation must be an actual holomorphic
function of the SAME parameter on the relevant overlap. These
lemmas use no formal tree indexing, no simple-zero assumption,
and no special degree. -/
module
public import GeneralMultibrot.ActualPrimitiveWeightedQuotientMaximum
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open scoped BigOperators ComplexConjugate
namespace GeneralMultibrot.ActualPrimitiveCommonObservationWeights
open GeneralMultibrot.ActualPrimitiveWeightedQuotientMaximum
set_option maxHeartbeats 3000000

variable {I J : Type*} [Fintype J] [DecidableEq I]
def error (group:J→I)(obs:J→ℂ→ℂ)(target:J→ℂ)(i:I)(z:ℂ):ℝ:=
  ∑j,if group j=i then ‖obs j z-target j‖^2 else 0

def weight (group:J→I)(obs:J→ℂ→ℂ)(target:J→ℂ)(b:ℝ)(i:I)(z:ℂ):ℝ:=
  b*((∑j,‖obs j z‖^2)-error group obs target i z+‖z‖^2)

private theorem actual_observation_completion (v t:ℂ):
    ‖v‖^2-‖v-t‖^2=(2*conj t*v-((‖t‖^2:ℝ):ℂ)).re:=by
  simp only[Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

/-- Exact weight decomposition: subtracting only the squared
distances to the selected chart observation vector removes those
nonnegative squares but substitutes their harmonic affine terms.
All other observation squares and |z|² remain positive. -/
theorem actual_observation_weight_equals_harmonic_plus_squares
    (group:J→I)(obs:J→ℂ→ℂ)(target:J→ℂ)(b:ℝ)(i:I)(z:ℂ):
    let H(z:ℂ):ℂ:=(b:ℂ)*∑j,if group j=i then
        2*conj (target j)*obs j z-((‖target j‖^2:ℝ):ℂ) else 0
    let A(j:J)(z:ℂ):ℂ:=if group j=i then 0 else obs j z
    weight group obs target b i z=(H z).re+b*(∑j,‖A j z‖^2)+b*‖z‖^2:=by
  dsimp[weight,error]
  have hsum: (∑j,‖obs j z‖^2)-(∑j,if group j=i then ‖obs j z-target j‖^2 else 0)=
      (∑j,(if group j=i then 2*conj (target j)*obs j z-((‖target j‖^2:ℝ):ℂ) else 0).re)+
      (∑j,‖if group j=i then (0:ℂ) else obs j z‖^2):=by
    rw[←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases he:group j=i
    · simp only[if_pos he,norm_zero,zero_pow (by norm_num:2≠0),add_zero]
      exact actual_observation_completion _ _
    · simp[he]
  rw[hsum]
  simp only[Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  ring

/-- No nonzero local maximum for the actual explicit chart
weight. The common family of observations is analytic on the
local domain, not merely a list of arbitrary scalar distances. -/
theorem actual_explicit_chart_weight_no_local_max
    (group:J→I)(obs:J→ℂ→ℂ)(target:J→ℂ){b:ℝ}(hb:0<b)(i:I)
    {Q:ℂ→ℂ}{x:ℂ}(hQ:∀ᶠ z in 𝓝 x,DifferentiableAt ℂ Q z)
    (hObs:∀j,∀ᶠ z in 𝓝 x,DifferentiableAt ℂ (obs j) z)
    (hQx:Q x≠0):
    ¬IsLocalMax (fun z:ℂ=>‖Q z‖*Real.exp (weight group obs target b i z)) x:=by
  classical
  let H(z:ℂ):ℂ:=(b:ℂ)*∑j,if group j=i then
        2*conj (target j)*obs j z-((‖target j‖^2:ℝ):ℂ) else 0
  let A(j:J)(z:ℂ):ℂ:=if group j=i then 0 else obs j z
  have hAll:∀ᶠ z in 𝓝 x,∀j,DifferentiableAt ℂ (obs j) z:=Filter.eventually_all.2 hObs
  have hH:∀ᶠ z in 𝓝 x,DifferentiableAt ℂ H z:=by
    filter_upwards[hAll] with z hz
    dsimp[H]
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_sum
    intro j hj
    by_cases he:group j=i
    · simp only[if_pos he]
      exact ((hz j).const_mul _).sub_const _
    · simp only[if_neg he]
      exact differentiableAt_const _
  have hA:∀j,∀ᶠ z in 𝓝 x,DifferentiableAt ℂ (A j) z:=by
    intro j
    by_cases hJ:group j=i
    · simp only[A,if_pos hJ]
      exact Eventually.of_forall fun _=>differentiableAt_const _
    · simpa only[A,if_neg hJ] using hObs j
  have hNo:=actual_no_positive_weighted_local_max hb hQ hH hA hQx
  have he:(fun z:ℂ=>‖Q z‖*Real.exp (weight group obs target b i z))=
      fun z:ℂ=>‖Q z‖*Real.exp ((H z).re+b*(∑j,‖A j z‖^2)+b*‖z‖^2):=by
    funext z
    rw[actual_observation_weight_equals_harmonic_plus_squares]
  rwa[he]

/-- The decisive boundary-comparison weight gain cancels the
whole common observation sum and the parameter quadratic.
Two genuinely overlapping chart errors suffice, independent
of how many other observations are in the finite family. -/
theorem actual_explicit_weight_gain
    (group:J→I)(obs:J→ℂ→ℂ)(target:J→ℂ){b M:ℝ}(hb:0<b)(hM:0<M)
    (hExp:M<Real.exp (2*b)){i j:I}{z:ℂ}
    (hi:3≤error group obs target i z)(hj:error group obs target j z≤1):
    M*Real.exp (weight group obs target b i z)<Real.exp (weight group obs target b j z):=by
  have hd:2*b≤weight group obs target b j z-weight group obs target b i z:=by
    dsimp[weight]
    have h:=mul_le_mul_of_nonneg_left (show 2≤error group obs target i z-error group obs target j z by linarith) hb.le
    nlinarith [h]
  have hGain:M<Real.exp (weight group obs target b j z-weight group obs target b i z):=
    hExp.trans_le (Real.exp_le_exp.mpr hd)
  calc
    M*Real.exp (weight group obs target b i z)<
      Real.exp (weight group obs target b j z-weight group obs target b i z)*
      Real.exp (weight group obs target b i z):=mul_lt_mul_of_pos_right hGain (Real.exp_pos _)
    _=Real.exp (weight group obs target b j z):=by rw[←Real.exp_add,sub_add_cancel]
end GeneralMultibrot.ActualPrimitiveCommonObservationWeights
