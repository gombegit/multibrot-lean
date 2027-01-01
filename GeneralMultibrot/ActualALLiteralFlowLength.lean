/- Recovery reconstruction: exact affine path length of one
literal actual partial lifted gap, needing differentiability only
on that gap (never on the nonexistent remainder of an escaping
vertical path). -/
module
public import GeneralMultibrot.ActualPrimitiveOmittedGapChain
public import GeneralMultibrot.ActualSmoothSubsegmentLength
public import GeneralMultibrot.PrimitiveQuantitative
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualSmoothSubsegmentLength
open GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualALLiteralFlowLength
set_option maxHeartbeats 2500000
local notation "Ipar"=>Ioo (0:ℝ) 1
theorem actual_partial_subsegment_length {g:ℝ→ℂ}
    {p q:ℝ} (hpq:p<q)(gd:DifferentiableOn ℝ g (Ioo p q))
    {ρ:ℂ→ℝ≥0∞} (hρ:Measurable ρ):
    ∃sd:DifferentiableOn ℝ (fun t:ℝ=>g (p+t*(q-p))) Ipar,
      length (smoothCurve (fun t:ℝ=>g (p+t*(q-p))) sd.continuousOn) ρ=
        ∫⁻t in Ioo p q,‖deriv g t‖ₑ*ρ (g t):=by
  let a:=q-p
  have ha:0<a:=sub_pos.mpr hpq
  let τ:ℝ→ℝ:=fun t=>p+t*a
  have hImg:τ '' Ipar=Ioo p q:=actual_affine_interval_image hpq
  have hMaps:MapsTo τ Ipar (Ioo p q):=fun t ht=>hImg ▸ mem_image_of_mem τ ht
  have τd:Differentiable ℝ τ:=by unfold τ;fun_prop
  have sd:DifferentiableOn ℝ (g∘τ) Ipar:=gd.comp τd.differentiableOn hMaps
  refine ⟨sd,?_⟩
  change length (smoothCurve (g∘τ) sd.continuousOn) ρ=∫⁻t in Ioo p q,‖deriv g t‖ₑ*ρ (g t)
  rw [actual_smooth_length_integral sd hρ]
  have hτder(t:ℝ):HasDerivAt τ a t:=by
    convert (hasDerivAt_const t p).add ((hasDerivAt_id' t).mul_const a) using 1
    <;> first | rfl | simp [Pi.add_apply]
  have hComp(t:ℝ)(ht:t∈Ipar):deriv (g∘τ) t=a•deriv g (τ t):=
    ((gd.differentiableAt (isOpen_Ioo.mem_nhds (hMaps ht))).hasDerivAt.scomp t (hτder t)).deriv
  have hInj:InjOn τ Ipar:=by
    intro x hx y hy he
    change p+x*a=p+y*a at he
    exact mul_right_cancel₀ ha.ne' (add_left_cancel he)
  have hF:∀t∈Ipar,HasFDerivWithinAt τ (ContinuousLinearMap.toSpanSingleton ℝ a) Ipar t:=fun t _=>(hτder t).hasFDerivAt.hasFDerivWithinAt
  have hChange:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_Ioo hF hInj
    (fun t:ℝ=>‖deriv g t‖ₑ*ρ (g t))
  rw [hImg] at hChange
  rw [hChange]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change ‖deriv (g∘τ) t‖ₑ*ρ (g (τ t))=ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ a).det| * (‖deriv g (τ t)‖ₑ*ρ (g (τ t)))
  rw [hComp t ht,ContinuousLinearMap.det_toSpanSingleton,abs_of_pos ha,←ofReal_norm,norm_smul,Real.norm_of_nonneg ha.le,
    ENNReal.ofReal_mul ha.le,ofReal_norm,mul_assoc]


theorem actual_projected_gap_flow_length {Λ S:Type}[MeasurableSpace Λ][MeasurableSpace S]
    {μ:Measure Λ}{AS:Measure S}{κ:ℝ≥0∞}(F:Flow μ AS κ)(π:S→ℂ)
    (ℓ:Λ){g:ℝ→ℂ}{s t:ℝ}(hst:s<t)(gd:DifferentiableOn ℝ g (Ioo s t))
    {J:Set ℝ}(hSub:Ioo s t⊆J)
    (hPos:∀u∈Ioo s t,π (F.pos (ℓ,u))=g u)
    (hSpeed:∀u∈Ioo s t,F.speed (ℓ,u)=‖deriv g u‖ₑ)
    {ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ)
    (hTest:1≤∫⁻u in Ipar,ρ (g (s+u*(t-s)))*‖deriv (fun v:ℝ=>g (s+v*(t-s))) u‖ₑ):
    1≤F.len (ρ∘π) ℓ J:=by
  obtain ⟨sd,hEq⟩:=actual_partial_subsegment_length hst gd hρ
  rw[actual_smooth_length_integral sd hρ] at hEq
  have hOne:1≤∫⁻u in Ioo s t,‖deriv g u‖ₑ*ρ (g u):=by
    rw[←hEq]
    simpa only[mul_comm] using hTest
  calc
    1≤∫⁻u in Ioo s t,‖deriv g u‖ₑ*ρ (g u):=hOne
    _=F.len (ρ∘π) ℓ (Ioo s t):=by
      unfold Flow.len
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u hu
      change ‖deriv g u‖ₑ*ρ (g u)=ρ (π (F.pos (ℓ,u)))*F.speed (ℓ,u)
      rw[hPos _ hu,hSpeed _ hu,mul_comm]
    _≤F.len (ρ∘π) ℓ J:=F.len_mono_set hSub

end GeneralMultibrot.ActualALLiteralFlowLength
