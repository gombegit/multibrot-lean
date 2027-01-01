/-
Private general-degree Multibrot. The flat central test metric
in an actual physical lifted rectangle is the LITERAL pullback
of the Euclidean support by its genuine conformal coordinate.
Its exact area and actual smooth path length, including points
outside the open trimmed support, are obtained from the actual
Jacobian and chain rule. This gives the physical metric needed
for AL8.1, not just a width bound or scalar area assumption.
-/
module
public import GeneralMultibrot.CanonicalActualCentralTrimMetric
public import GeneralMultibrot.SmoothPhysicalOverflow

@[expose] public section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ParametricWidth

/-- Physical support retains the true chosen actual chart domain,
never any other inverse sheet. -/
def pulledFlatSupport (U Z:Set ℂ) (Q:ℂ→ℂ) : Set ℂ := U∩Q⁻¹'Z

def pulledFlatMetric (U Z:Set ℂ) (Q:ℂ→ℂ) : ℂ→ℝ≥0∞ :=
  (pulledFlatSupport U Z Q).indicator (fun w=>‖deriv Q w‖ₑ)

theorem pulledFlatSupport_open {U Z:Set ℂ} (hU:IsOpen U) (hZ:IsOpen Z)
    {Q:ℂ→ℂ} (Qd:DifferentiableOn ℂ Q U) :
    IsOpen (pulledFlatSupport U Z Q) :=
  Qd.continuousOn.isOpen_inter_preimage hU hZ

theorem pulledFlatMetric_measurable {U Z:Set ℂ} (hU:IsOpen U) (hZ:IsOpen Z)
    {Q:ℂ→ℂ} (Qd:DifferentiableOn ℂ Q U) :
    Measurable (pulledFlatMetric U Z Q) :=
  (measurable_deriv Q).enorm.indicator (pulledFlatSupport_open hU hZ Qd).measurableSet

/-- Exact physical metric energy through an actual injective
holomorphic rectangle coordinate. Every target support point lies
in the chart image, and change of variables uses the true
determinant rather than assuming conformal width invariance. -/
theorem actual_pulled_flat_area {U Z:Set ℂ} (hU:IsOpen U) (hZ:IsOpen Z)
    {Q:ℂ→ℂ} (Qd:DifferentiableOn ℂ Q U) (Qi:InjOn Q U)
    (hCov:Z⊆Q '' U) :
    (∫⁻ w,(pulledFlatMetric U Z Q w)^2)=volume Z := by
  let D:=pulledFlatSupport U Z Q
  have hD:IsOpen D:=pulledFlatSupport_open hU hZ Qd
  have hDU:D⊆U:=inter_subset_left
  have hImage:Q '' D=Z := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨w,hw,rfl⟩;exact hw.2
    · intro z hz
      obtain ⟨w,hw,rfl⟩:=hCov hz
      exact ⟨w,⟨hw,hz⟩,rfl⟩
  have hDeriv : ∀ w∈D,HasFDerivWithinAt Q
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv Q w)).restrictScalars ℝ) D w :=
    fun w hw=>((Qd.differentiableAt (hU.mem_nhds (hDU hw))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hJac:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD.measurableSet hDeriv (Qi.mono hDU) (fun _=>(1:ℝ≥0∞))
  rw [hImage] at hJac
  have hEq : (fun w=>(pulledFlatMetric U Z Q w)^2)=D.indicator (fun w=>‖deriv Q w‖ₑ^2) := by
    funext w;by_cases hw:w∈D <;> simp [D,pulledFlatMetric,hw]
  rw [hEq,lintegral_indicator hD.measurableSet]
  have hJac' : volume Z=∫⁻ w in D,‖deriv Q w‖ₑ^2 := by
    convert hJac using 1
    · rw [lintegral_const,one_mul,Measure.restrict_apply_univ]
    · congr 1
      funext w
      rw [GeneralMultibrot.Levin.abs_det_complex_mul,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,mul_one]
  exact hJac'.symm

/-- Exact literal smooth length under a genuine conformal chart.
Identifies the actual physical metric, not only its extremal
width infimum. -/
theorem actual_pulled_flat_length {U Z:Set ℂ} (hU:IsOpen U) (hZ:IsOpen Z)
    {Q:ℂ→ℂ} (Qd:DifferentiableOn ℂ Q U) {g:ℝ→ℂ}
    (gd:DifferentiableOn ℝ g I) (gm:MapsTo g I U) :
    length (smoothCurve g gd.continuousOn) (pulledFlatMetric U Z Q)=
      length (smoothCurve (Q∘g) (Qd.continuousOn.comp gd.continuousOn gm)) (flatMetric Z) := by
  have hder (t:ℝ) (ht:t∈I) : deriv (Q∘g) t=deriv g t*deriv Q (g t) :=
    ((Qd.differentiableAt (hU.mem_nhds (gm ht))).hasDerivAt.scomp t
      (gd.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt).deriv
  have hg:=continuousOn_iff_continuous_restrict.mp gd.continuousOn
  have hQg:=continuousOn_iff_continuous_restrict.mp (Qd.continuousOn.comp gd.continuousOn gm)
  have hρ:Measurable (pulledFlatMetric U Z Q):=pulledFlatMetric_measurable hU hZ Qd
  have hFlat:Measurable (flatMetric Z):=measurable_one.indicator hZ.measurableSet
  have hgm:Measurable (fun t:I=>‖deriv g t‖ₑ):=(measurable_deriv g).enorm.comp measurable_subtype_coe
  have hQgm:Measurable (fun t:I=>‖deriv (Q∘g) t‖ₑ):=(measurable_deriv _).enorm.comp measurable_subtype_coe
  unfold length smoothCurve
  change (∫⁻ t:I,pulledFlatMetric U Z Q (g t) ∂(volume.comap Subtype.val).withDensity (fun t=>‖deriv g t‖ₑ))=
    ∫⁻ t:I,flatMetric Z ((Q∘g) t) ∂(volume.comap Subtype.val).withDensity (fun t=>‖deriv (Q∘g) t‖ₑ)
  rw [lintegral_withDensity_eq_lintegral_mul _ hgm (g:=fun t:I=>pulledFlatMetric U Z Q (g t)) (hρ.comp hg.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hQgm (g:=fun t:I=>flatMetric Z ((Q∘g) t)) (hFlat.comp hQg.measurable)]
  apply lintegral_congr
  intro t
  have hu:=gm t.2
  change ‖deriv g t‖ₑ*pulledFlatMetric U Z Q (g t)=‖deriv (Q∘g) t‖ₑ*flatMetric Z ((Q∘g) t)
  rw [hder _ t.2,enorm_mul]
  by_cases ht:Q (g t)∈Z
  · simp [pulledFlatMetric,pulledFlatSupport,flatMetric,hu,ht,Function.comp_apply]
  · simp [pulledFlatMetric,pulledFlatSupport,flatMetric,hu,ht,Function.comp_apply]

/-- The actual central rectangle metric has exact required area
and is admissible on every complete true central crossing of the
physical univalent lifted rectangle. -/
theorem actual_pulled_central_trim {B:ℝ} (hB:5<B) {U:Set ℂ} (hU:IsOpen U)
    {Q:ℂ→ℂ} (Qd:DifferentiableOn ℂ Q U) (Qi:InjOn Q U)
    (hCov:Ioo 0 B ×ℂ Ioo 0 1=Q '' U) :
    let Z:=Ioo (1:ℝ) (B-1) ×ℂ Ioo 0 1
    let ρ:=pulledFlatMetric U Z Q
    Measurable ρ∧(∫⁻ w,(ρ w)^2)=ENNReal.ofReal (B-2)∧
      ∀ {g:ℝ→ℂ} (gd:DifferentiableOn ℝ g I) (gm:MapsTo g I U),
        (∀ t>0,∃ y∈I,(Q (g y)).im<t)→
        (∀ t<1,∃ y∈I,t<(Q (g y)).im)→
        (∀ t<2,∃ y∈I,t<(Q (g y)).re)→
        (∀ t>B-2,∃ y∈I,(Q (g y)).re<t)→
        1≤length (smoothCurve g gd.continuousOn) ρ := by
  dsimp only
  let Z:=Ioo (1:ℝ) (B-1) ×ℂ Ioo 0 1
  have hZ:IsOpen Z:=isOpen_Ioo.reProdIm isOpen_Ioo
  have hZsub:Z⊆Q '' U := by
    rw [←hCov];intro z hz
    exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
  refine ⟨pulledFlatMetric_measurable hU hZ Qd,?_,?_⟩
  · rw [actual_pulled_flat_area hU hZ Qd Qi hZsub]
    rw [show Z=Ioo (1:ℝ) (B-1) ×ℂ Ioo 0 1 from rfl,GeneralMultibrot.CanonicalIdeal.strip_vol measurableSet_Ioo,
      Real.volume_Ioo,ENNReal.ofReal_one,mul_one]
    congr 1
    ring
  · intro g gd gm hb ht hL hR
    rw [actual_pulled_flat_length hU hZ Qd gd gm]
    have hMaps:MapsTo (Q∘g) I (Ioo 0 B ×ℂ Ioo 0 1):=fun t ht=>hCov.symm ▸ ⟨g t,gm ht,rfl⟩
    exact actual_central_end_trim hB ((Qd.restrictScalars ℝ).comp gd gm) hMaps hb ht hL hR

end GeneralMultibrot.RectangularTrimming
