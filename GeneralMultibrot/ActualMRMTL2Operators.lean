/- Actual complex-linear L² Beurling and Linf multiplication operators,
and the analytic resolvent for non-scalar holomorphic families of
Beltrami coefficients. No pointwise analytic dependence assumption on
the inverse operator is introduced. -/
module
public import GeneralMultibrot.RigidityMRMT
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
@[expose] public section
noncomputable section
open Set Filter Complex MeasureTheory
open scoped ENNReal NNReal
open NoWanderingDomains
namespace GeneralMultibrot.ActualMRMTL2Operators
set_option maxHeartbeats 3500000

abbrev L2:=Lp ℂ (2:ℝ≥0∞) (volume:Measure ℂ)
abbrev Linf:=Lp ℂ (⊤:ℝ≥0∞) (volume:Measure ℂ)
abbrev Op2:=L2→L[ℂ]L2

def Blinear:L2→ₗ[ℂ]L2 where
  toFun f:=(memLp_beurling (Lp.memLp f)).toLp (beurling f)
  map_add' f g:=by
    apply Lp.ext
    have hfg:MemLp ((f:ℂ→ℂ)+(g:ℂ→ℂ)) 2 volume:=(Lp.memLp f).add (Lp.memLp g)
    have hC:=beurling_congr_ae (Lp.memLp (f+g)) hfg (Lp.coeFn_add f g)
    have hA:=beurling_add_ae (Or.inl (Lp.memLp f)) (Or.inl (Lp.memLp g))
    filter_upwards [MemLp.coeFn_toLp (memLp_beurling (Lp.memLp (f+g))), hC,hA,
      Lp.coeFn_add ((memLp_beurling (Lp.memLp f)).toLp (beurling f))
        ((memLp_beurling (Lp.memLp g)).toLp (beurling g)),
      MemLp.coeFn_toLp (memLp_beurling (Lp.memLp f)),MemLp.coeFn_toLp (memLp_beurling (Lp.memLp g))]
      with z h1 h2 h3 h4 h5 h6
    simp only [Pi.add_apply] at *
    rw [h4,h5,h6,h1,h2,h3]
  map_smul' a f:=by
    apply Lp.ext
    have haf:MemLp (a•(f:ℂ→ℂ)) 2 volume:=(Lp.memLp f).const_smul a
    have hC:=beurling_congr_ae (Lp.memLp (a•f)) haf (Lp.coeFn_smul a f)
    have hS:=beurling_smul_ae a (Or.inl (Lp.memLp f))
    filter_upwards [MemLp.coeFn_toLp (memLp_beurling (Lp.memLp (a•f))),hC,hS,
      Lp.coeFn_smul a ((memLp_beurling (Lp.memLp f)).toLp (beurling f)),
      MemLp.coeFn_toLp (memLp_beurling (Lp.memLp f))] with z h1 h2 h3 h4 h5
    simp only [Pi.smul_apply,RingHom.id_apply] at *
    rw [h4,h5,h1,h2,h3]
    try rfl

lemma Blinear_ae (f:L2):(Blinear f:ℂ→ℂ)=ᵐ[volume]beurling f:=
  MemLp.coeFn_toLp (memLp_beurling (Lp.memLp f))

theorem Blinear_norm (f:L2):‖Blinear f‖=‖f‖:=by
  simp only [Lp.norm_def]
  rw [eLpNorm_congr_ae (Blinear_ae f),beurling_l2_isometry (Lp.memLp f)]

def B2:Op2:=Blinear.mkContinuous 1 (fun f=>by rw [Blinear_norm,one_mul])

lemma B2_ae (f:L2):(B2 f:ℂ→ℂ)=ᵐ[volume]beurling f:=Blinear_ae f

lemma B2_norm_le:‖B2‖≤1:=LinearMap.mkContinuous_norm_le _ zero_le_one _

def mult2:Linf→L[ℂ]Op2:=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2

lemma mult2_ae (μ:Linf)(f:L2):(mult2 μ f:ℂ→ℂ)=ᵐ[volume](fun z=>μ z*f z):=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=2) μ f

lemma mult2_bound (μ:Linf):‖mult2 μ‖≤‖μ‖:=by
  have h':‖mult2‖≤‖ContinuousLinearMap.mul ℂ ℂ‖:=ContinuousLinearMap.norm_holderL_le _
  have h:‖mult2‖≤1:=h'.trans (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  exact (mult2.le_opNorm μ).trans (by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg μ))

def Bμ:Linf→L[ℂ]Op2:=
  ((ContinuousLinearMap.compL ℂ L2 L2 L2).flip B2).comp mult2

lemma Bμ_apply (μ:Linf)(h:L2):Bμ μ h=mult2 μ (B2 h):=rfl

lemma Bμ_ae (μ:Linf)(h:L2):(Bμ μ h:ℂ→ℂ)=ᵐ[volume](fun z=>μ z*beurling h z):=by
  rw [Bμ_apply]
  exact (mult2_ae μ (B2 h)).trans ((B2_ae h).mono (fun z hz=>by
    change μ z*B2 h z=μ z*beurling h z
    rw [hz]))

lemma Bμ_bound (μ:Linf):‖Bμ μ‖≤‖μ‖:=by
  have h:‖Bμ μ‖≤‖mult2 μ‖*‖B2‖:=ContinuousLinearMap.opNorm_comp_le _ _
  exact h.trans ((mul_le_mul (mult2_bound μ) B2_norm_le (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))

def coeffInf (b:BeltramiCoeff):Linf:=
  MemLp.toLp b.μ (by
    rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero,eLpNorm_exponent_top b.measurable.aestronglyMeasurable]
    exact lt_of_le_of_lt b.bound.le ENNReal.one_lt_top)

lemma coeffInf_ae (b:BeltramiCoeff):(coeffInf b:ℂ→ℂ)=ᵐ[volume]b.μ:=
  MemLp.coeFn_toLp _

lemma coeffInf_norm (b:BeltramiCoeff):‖coeffInf b‖=b.normInf:=by
  rw [Lp.norm_def,eLpNorm_congr_ae (coeffInf_ae b),eLpNorm_exponent_top b.measurable.aestronglyMeasurable]
  rfl

def indicator2 (K:Set ℂ)(hK:IsCompact K):L2:=
  MemLp.toLp (K.indicator (fun _=> (1:ℂ))) (by
    rw [memLp_indicator_iff_restrict hK.isClosed.measurableSet.nullMeasurableSet]
    letI:IsFiniteMeasure (volume.restrict K):=⟨by
      rw [Measure.restrict_apply_univ];exact hK.measure_lt_top⟩
    exact memLp_const _)

lemma indicator2_ae (K:Set ℂ)(hK:IsCompact K):(indicator2 K hK:ℂ→ℂ)=ᵐ[volume]
    K.indicator (fun _=>(1:ℂ)):=MemLp.coeFn_toLp _

def solveField (K:Set ℂ)(hK:IsCompact K)(μ:Linf):L2:=
  Ring.inverse (1-Bμ μ) (mult2 μ (indicator2 K hK))

theorem solveField_equation (K:Set ℂ)(hK:IsCompact K){μ:Linf}(hμ:‖μ‖<1):
    solveField K hK μ=Bμ μ (solveField K hK μ)+mult2 μ (indicator2 K hK):=by
  have hu:IsUnit (1-Bμ μ):=isUnit_one_sub_of_norm_lt_one ((Bμ_bound μ).trans_lt hμ)
  have he:(1-Bμ μ)*Ring.inverse (1-Bμ μ)=1:=Ring.mul_inverse_cancel _ hu
  have hf:=congrArg (fun A:Op2=>A (mult2 μ (indicator2 K hK))) he
  change (1-Bμ μ) (solveField K hK μ)=mult2 μ (indicator2 K hK) at hf
  change solveField K hK μ-Bμ μ (solveField K hK μ)=_ at hf
  rw [sub_eq_iff_eq_add] at hf
  simpa [add_comm] using hf

/-- The exact L² Neumann field varies holomorphically with arbitrary
Banach-space complex holomorphic Linf coefficient families. -/
theorem solveField_differentiableOn {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {V:Set E}{μ:E→Linf}(hμ:DifferentiableOn ℂ μ V)(hNorm:∀t∈V,‖μ t‖<1)
    (K:Set ℂ)(hK:IsCompact K):
    DifferentiableOn ℂ (fun t=>solveField K hK (μ t)) V:=by
  have hA:DifferentiableOn ℂ (fun t=>1-Bμ (μ t)) V:=
    (differentiableOn_const (c:=(1:Op2))).sub (Bμ.differentiable.comp_differentiableOn hμ)
  have hI:DifferentiableOn ℂ (fun t=>Ring.inverse (1-Bμ (μ t))) V:=
    hA.inverse (fun t ht=>isUnit_one_sub_of_norm_lt_one ((Bμ_bound _).trans_lt (hNorm _ ht)))
  have hR:DifferentiableOn ℂ (fun t=>mult2 (μ t) (indicator2 K hK)) V:=
    (mult2.differentiable.comp_differentiableOn hμ).clm_apply (differentiableOn_const _)
  exact hI.clm_apply hR

end GeneralMultibrot.ActualMRMTL2Operators
