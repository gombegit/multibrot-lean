/-
Private general-degree Multibrot. Exact speed-measure transport of an
actual smooth curve under a holomorphic local immersion, and pushforward
of a single test metric on an actual coordinate domain. This ties proper
marked paths and derivative scalings to the checked physical W3 theorem.
-/
module
public import GeneralMultibrot.CanonicalSidePathWindow

@[expose] public section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.PhysicalHolomorphicWidth (scale actual_holomorphic_overflow_width)
open GeneralMultibrot.HolomorphicImmersionArea (physicalArea)
open GeneralMultibrot.LocalPathWidthTransfer (locallyInjective)

/-- The same genuine arclength curve, with its codomain restricted to an
actual chart domain and no change of parameter or length measure. -/
def smoothCurveIn {U : Set ℂ} (g : ℝ→ℂ) (hg : ContinuousOn g I) (hm : MapsTo g I U) : Curve I U :=
  ⟨⟨fun t=>⟨g t,hm t.2⟩,(continuousOn_iff_continuous_restrict.1 hg).subtype_mk _⟩,
    (smoothCurve g hg).len⟩

/-- Holomorphic immersion sends the actual speed measure to its derivative
scale, exactly the `scaleCurve` used in physical width transfer. -/
theorem smooth_projection_scale {U : Set ℂ} (hU : IsOpen U) {Q : ℂ→ℂ}
    (Qd : DifferentiableOn ℂ Q U) (hp : Continuous (fun z : U=>Q z))
    {g : ℝ→ℂ} (gd : DifferentiableOn ℝ g I) (gm : MapsTo g I U) :
    project hp (scaleCurve (fun z : U=>scale Q z) (smoothCurveIn g gd.continuousOn gm)) =
      smoothCurve (Q ∘ g) (Qd.continuousOn.comp gd.continuousOn gm) := by
  have hder : ∀ t∈I,deriv (Q ∘ g) t=deriv g t*deriv Q (g t) := by
    intro t ht
    exact ((Qd.differentiableAt (hU.mem_nhds (gm ht))).hasDerivAt.scomp t
      (gd.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt).deriv
  have hm₁ : Measurable (fun t : I=>‖deriv g t‖ₑ) := (measurable_deriv g).eNorm.comp measurable_subtype_coe
  have hm₂ : Measurable (fun t : I=>‖deriv Q (g t)‖ₑ) := (measurable_deriv Q).eNorm.comp
    (continuousOn_iff_continuous_restrict.1 gd.continuousOn).measurable
  have he : (fun t : I=>‖deriv (Q ∘ g) t‖ₑ) = (fun t : I=>‖deriv g t‖ₑ*‖deriv Q (g t)‖ₑ) := by
    funext t
    rw [hder t t.2,enorm_mul]
  unfold project scaleCurve smoothCurveIn smoothCurve
  congr 1
  change ((volume.comap (Subtype.val : I→ℝ)).withDensity (fun t=>‖deriv g t‖ₑ)).withDensity
    (fun t=>‖deriv Q (g t)‖ₑ)=(volume.comap (Subtype.val : I→ℝ)).withDensity (fun t=>‖deriv (Q ∘ g) t‖ₑ)
  rw [he,← withDensity_mul _ hm₁ hm₂]
  rfl

/-- A noncritical holomorphic map is an honest local injection in the
subtype chart topology. -/
theorem actual_holomorphic_local_inj {U : Set ℂ} (hU : IsOpen U) {Q : ℂ→ℂ}
    (Qd : DifferentiableOn ℂ Q U) (Qne : ∀ z∈U,deriv Q z≠0) :
    locallyInjective (fun z : U=>Q z) := by
  intro z
  have h := ((Qd.analyticAt (hU.mem_nhds z.2)).hasStrictDerivAt).hasStrictFDerivAt_equiv (Qne z z.2)
  let V := (h.toOpenPartialHomeomorph Q).source
  have hV : V∈𝓝 (z:ℂ) := (h.toOpenPartialHomeomorph Q).open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source
  refine ⟨Subtype.val⁻¹'V,continuous_subtype_val.continuousAt.preimage_mem_nhds hV,?_⟩
  intro x hx y hy he
  exact Subtype.ext ((h.toOpenPartialHomeomorph Q).injOn hx hy he)

/-- A single flat window in a genuine coordinate domain controls arbitrary
physical smooth paths admitting actual smooth lifts in that domain, even
when the immersion has arbitrary/infinite sheets. -/
theorem actual_smooth_overflow_window {U S : Set ℂ} (hU : IsOpen U) (hS : MeasurableSet S)
    [PolishSpace U] {Q : ℂ→ℂ} (Qd : DifferentiableOn ℂ Q U)
    (Qne : ∀ z∈U,deriv Q z≠0) (Γ : Set (Curve I ℂ))
    (hΓ : ∀ γ∈Γ,∃ (g : ℝ→ℂ) (gd : DifferentiableOn ℝ g I) (gm : MapsTo g I U),
      γ=smoothCurve (Q ∘ g) (Qd.continuousOn.comp gd.continuousOn gm) ∧
      1≤length (smoothCurve g gd.continuousOn) (flatMetric S)) :
    width volume Γ≤volume S := by
  let p : U→ℂ := fun z=>Q z
  have hp : Continuous p := continuousOn_iff_continuous_restrict.1 Qd.continuousOn
  have hli : locallyInjective p := actual_holomorphic_local_inj hU Qd Qne
  let Γ' : Set (Curve I U) := {β|∃ (g : ℝ→ℂ) (gd : DifferentiableOn ℝ g I) (gm : MapsTo g I U),
    β=smoothCurveIn g gd.continuousOn gm ∧ 1≤length (smoothCurve g gd.continuousOn) (flatMetric S)}
  refine (actual_holomorphic_overflow_width hU Qd hp hli Γ Γ' ?_).trans ?_
  · intro γ hγ
    obtain ⟨g,gd,gm,rfl,hlen⟩ := hΓ γ hγ
    refine ⟨smoothCurveIn g gd.continuousOn gm,⟨g,gd,gm,rfl,hlen⟩,?_⟩
    rw [smooth_projection_scale hU Qd hp gd gm]
    exact ⟨ContinuousMap.id _,by simp⟩
  let ρ : U→ℝ≥0∞ := fun z=>flatMetric S z
  have ha : admissible Γ' ρ := by
    refine ⟨(measurable_one.indicator hS).comp measurable_subtype_coe,?_⟩
    intro β hβ
    obtain ⟨g,gd,gm,rfl,hlen⟩ := hβ
    exact hlen
  refine (width_le_area (ν:=physicalArea U) ha).trans ?_
  change (∫⁻ z : U,(flatMetric S z)^2 ∂volume.comap Subtype.val)≤volume S
  rw [lintegral_subtype_comap hU.measurableSet (fun z=>(flatMetric S z)^2)]
  have he : (fun z=>(flatMetric S z)^2)=S.indicator (fun _=>(1:ℝ≥0∞)) := by
    funext z; by_cases h : z∈S <;> simp [flatMetric,h]
  rw [he]
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq (by rw [lintegral_indicator_const hS,one_mul])

end GeneralMultibrot.RectangularTrimming
