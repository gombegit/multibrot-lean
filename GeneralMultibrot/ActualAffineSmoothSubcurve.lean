/-
Private general-degree Multibrot AL5.4. The actual normalized
smooth piece of a leaf is a ParametricWidth.Subcurve, with the
whole pushforward of its true derivative speed measure bounded
by the original speed measure. This proves more than merely
metric-length comparisons for functions on the image: repeated
visits and both orientations are valid in the actual parameter.
-/
module
public import GeneralMultibrot.ActualSmoothSubsegmentLength
public import GeneralMultibrot.SmoothPhysicalOverflow

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve smoothCurveIn smooth_projection_scale)
open GeneralMultibrot.PhysicalHolomorphicWidth (scale)
noncomputable section
namespace GeneralMultibrot.ActualAffineSmoothSubcurve
set_option maxHeartbeats 1800000
local notation "I"=>Ioo (0:ℝ) 1

/-- Actual affine normalization of any oriented subinterval of a
true smooth leaf, with the genuine pushed speed measure. -/
theorem actual_affine_smooth_subcurve {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g I)
    {p a:ℝ}(ha:a≠0)(tm:MapsTo (fun t:ℝ=>p+t*a) I I):
    ∃sd:DifferentiableOn ℝ (fun t:ℝ=>g (p+t*a)) I,
      Subcurve (smoothCurve g gd.continuousOn) (smoothCurve (fun t:ℝ=>g (p+t*a)) sd.continuousOn):=by
  let τ:ℝ→ℝ:=fun t=>p+t*a
  have τd:Differentiable ℝ τ:=by unfold τ;fun_prop
  have sd:DifferentiableOn ℝ (g∘τ) I:=gd.comp τd.differentiableOn tm
  let T:C(I,I):=⟨fun t=>⟨τ t,tm t.2⟩,(τd.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨sd,⟨T,by ext t;rfl,?_⟩⟩
  have hτder(t:ℝ):HasDerivAt τ a t:=by
    convert (hasDerivAt_const t p).add ((hasDerivAt_id' t).mul_const a) using 1
    <;> first | rfl | simp [Pi.add_apply]
  have hComp(t:ℝ)(ht:t∈I):deriv (g∘τ) t=a•deriv g (τ t):=
    ((gd.differentiableAt (isOpen_Ioo.mem_nhds (tm ht))).hasDerivAt.scomp t (hτder t)).deriv
  have hInj:Injective τ:=by
    intro x y he
    change p+x*a=p+y*a at he
    exact mul_right_cancel₀ ha (add_left_cancel he)
  refine Measure.le_iff.mpr ?_
  intro B hB
  rw [Measure.map_apply T.continuous.measurable hB]
  let B₀:Set ℝ:=(Subtype.val:I→ℝ) '' (T⁻¹'B)
  let B₁:Set ℝ:=(Subtype.val:I→ℝ) '' B
  have hMe:MeasurableEmbedding (Subtype.val:I→ℝ):=MeasurableEmbedding.subtype_coe measurableSet_Ioo
  have hB₀:MeasurableSet B₀:=hMe.measurableSet_image.mpr (hB.preimage T.continuous.measurable)
  have hB₁:MeasurableSet B₁:=hMe.measurableSet_image.mpr hB
  have hBsub:B₀⊆I:=by rintro _ ⟨t,ht,rfl⟩;exact t.2
  have hIm:τ '' B₀⊆B₁:=by
    rintro _ ⟨t,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨T s,hs,rfl⟩
  change (((volume.comap (Subtype.val:I→ℝ)).withDensity fun t=>‖deriv (g∘τ) t‖ₑ) (T⁻¹'B))≤
    ((volume.comap (Subtype.val:I→ℝ)).withDensity fun t=>‖deriv g t‖ₑ) B
  rw [withDensity_apply _ (hB.preimage T.continuous.measurable),withDensity_apply _ hB,
    setLIntegral_subtype measurableSet_Ioo (T⁻¹'B) (fun t:ℝ=>‖deriv (g∘τ) t‖ₑ),
    setLIntegral_subtype measurableSet_Ioo B (fun t:ℝ=>‖deriv g t‖ₑ)]
  have hF:∀t∈B₀,HasFDerivWithinAt τ (ContinuousLinearMap.toSpanSingleton ℝ a) B₀ t:=fun t _=>(hτder t).hasFDerivAt.hasFDerivWithinAt
  have hChange:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB₀ hF hInj.injOn (fun t:ℝ=>‖deriv g t‖ₑ)
  calc
    (∫⁻t in B₀,‖deriv (g∘τ) t‖ₑ)=(∫⁻t in τ '' B₀,‖deriv g t‖ₑ):=by
      rw [hChange]
      apply setLIntegral_congr_fun hB₀
      intro t ht
      change ‖deriv (g∘τ) t‖ₑ=ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ a).det| * ‖deriv g (τ t)‖ₑ
      rw [hComp t (hBsub ht),ContinuousLinearMap.det_toSpanSingleton,←ofReal_norm,norm_smul,Real.norm_eq_abs,
        ENNReal.ofReal_mul (abs_nonneg a),ofReal_norm]
    _≤_:=lintegral_mono' (Measure.restrict_mono hIm le_rfl) le_rfl

/-- The real projected analytic lifted piece is a true subcurve
of the original smooth leaf. This exact W3 input follows from
curve identity on positive time, not an assumed length relation. -/
theorem actual_analytic_subpiece_overflow {X:Set ℂ}(hX:IsOpen X){Iota:ℂ→ℂ}
    (Id:DifferentiableOn ℂ Iota X)(Ic:Continuous (fun z:X=>Iota z))
    {γ:ℝ→ℂ}(γd:DifferentiableOn ℝ γ I){β:ℝ→ℂ}(βd:DifferentiableOn ℝ β I)(βm:MapsTo β I X)
    {p a:ℝ}(ha:a≠0)(tm:MapsTo (fun t:ℝ=>p+t*a) I I)
    (hRel:∀t∈I,Iota (β t)=γ (p+t*a)):
    Subcurve (smoothCurve γ γd.continuousOn)
      (project Ic (scaleCurve (fun z:X=>scale Iota z) (smoothCurveIn β βd.continuousOn βm))):=by
  rw [smooth_projection_scale hX Id Ic βd βm]
  obtain ⟨sd,hSub⟩:=actual_affine_smooth_subcurve γd ha tm
  have hEq: smoothCurve (Iota∘β) (Id.continuousOn.comp βd.continuousOn βm)=
      smoothCurve (fun t:ℝ=>γ (p+t*a)) sd.continuousOn:=by
    unfold smoothCurve
    congr 1
    · ext t;exact hRel t t.2
    · apply congrArg ((volume.comap (Subtype.val:I→ℝ)).withDensity)
      funext t
      have hNt:∀ᶠ s in 𝓝 (t:ℝ),s∈I:=isOpen_Ioo.mem_nhds t.2
      have he:(Iota∘β)=ᶠ[𝓝 (t:ℝ)] (fun s:ℝ=>γ (p+s*a)):=hNt.mono fun s hs=>hRel s hs
      rw [he.deriv_eq]
  rwa [hEq]

end GeneralMultibrot.ActualAffineSmoothSubcurve
