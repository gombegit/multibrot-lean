/-
Private general-degree Multibrot. Physical modulus of a proper marked
same-end family with a full turn of deck displacement is at most h, the
height of its actual peripheral strip. This is the uniform exclusion of
large-winding flower-trivial side classes at large width records.
-/
module
public import GeneralMultibrot.CanonicalPeripheralMetric
public import GeneralMultibrot.CanonicalActualPhysicalSideWidth

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.AnnularCollarCover (annularExp roundAnnulus annularExp_maps annularExp_deriv)
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.RectangularTrimming (smoothCurve smoothCurveIn flatMetric unit_of_coordinate smooth_projection_scale actual_holomorphic_local_inj)
open GeneralMultibrot.ParametricWidth (Curve length width scaleCurve project admissible width_le_area)
open GeneralMultibrot.PhysicalHolomorphicWidth (scale actual_holomorphic_overflow_width)
open GeneralMultibrot.HolomorphicImmersionArea (physicalArea)

abbrev FarI := Ioo (0:ℝ) 1

/-- Exact flat-metric arclength equality through the annular exponential. -/
theorem peripheral_flat_length {f : ℝ→ℂ} (fd : DifferentiableOn ℝ f FarI) :
    length (smoothCurve (annularExp ∘ f) ((show Continuous annularExp from by unfold annularExp; fun_prop).comp_continuousOn fd.continuousOn)) peripheralDensity =
      length (smoothCurve f fd.continuousOn) (fun _=>1) := by
  have hder : ∀ t∈FarI,deriv (annularExp ∘ f) t=deriv f t*((2*π:ℂ)*annularExp (f t)) :=
    fun t ht=>((annularExp_deriv (f t)).scomp t (fd.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt).deriv
  have hc : Continuous annularExp := by unfold annularExp; fun_prop
  have hM : Measurable (fun t : FarI=>peripheralDensity (annularExp (f t))) :=
    peripheralDensity_meas.comp (hc.comp (continuousOn_iff_continuous_restrict.mp fd.continuousOn)).measurable
  have hf : Measurable (fun t : FarI=>‖deriv f t‖ₑ) := (measurable_deriv f).enorm.comp measurable_subtype_coe
  have hg : Measurable (fun t : FarI=>‖deriv (annularExp ∘ f) t‖ₑ) := (measurable_deriv (annularExp ∘ f)).enorm.comp measurable_subtype_coe
  unfold length smoothCurve
  change (∫⁻ t : FarI,peripheralDensity (annularExp (f t)) ∂((volume.comap (Subtype.val : FarI→ℝ)).withDensity fun t=>‖deriv (annularExp ∘ f) t‖ₑ))=
    ∫⁻ t : FarI,(1:ℝ≥0∞) ∂((volume.comap (Subtype.val : FarI→ℝ)).withDensity fun t=>‖deriv f t‖ₑ)
  rw [lintegral_withDensity_eq_lintegral_mul _ hg (g:=fun t : FarI=>peripheralDensity (annularExp (f t))) hM,
    lintegral_withDensity_eq_lintegral_mul _ hf (g:=fun _ : FarI=>(1:ℝ≥0∞)) measurable_one]
  apply lintegral_congr
  intro t
  change ‖deriv (annularExp ∘ f) t‖ₑ*peripheralDensity (annularExp (f t)) = ‖deriv f t‖ₑ*1
  rw [hder _ t.2,enorm_mul,peripheralDensity,mul_assoc]
  have hne : ‖(2*π:ℂ)*annularExp (f t)‖ₑ≠0 := by
    have e := (annularExp_deriv (f t)).deriv ▸ GeneralMultibrot.AnnularCollarCover.annularExp_deriv_ne (f t)
    simpa using e
  rw [ENNReal.mul_inv_cancel hne eNorm_ne_top]

/-- A full deck-turn difference between the two genuine ideal endpoint
coordinates forces unit arclength in the flat annular metric. -/
theorem peripheral_far_length {f : ℝ→ℂ} (fd : DifferentiableOn ℝ f FarI)
    {x y : ℝ} (hfar : 1≤|x-y|)
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 ((x:ℂ)*Complex.I)))
    (h1 : Tendsto f (𝓝[<] 1) (𝓝 ((y:ℂ)*Complex.I))) :
    1≤length (smoothCurve f fd.continuousOn) (fun _=>1) := by
  have hf : ContinuousOn (fun t : ℝ=>(f t).im) FarI := continuous_im.comp_continuousOn fd.continuousOn
  have h0' : Tendsto (fun t : ℝ=>(f t).im) (𝓝[>] 0) (𝓝 x) := by
    simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp h0
  have h1' : Tendsto (fun t : ℝ=>(f t).im) (𝓝[<] 1) (𝓝 y) := by
    simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp h1
  have e : (fun _ : ℂ=>(1:ℝ≥0∞))=flatMetric univ := by funext z; simp [flatMetric]
  rw [e]
  apply unit_of_coordinate fd MeasurableSet.univ imCLM (fun z=>abs_im_le_norm z) (a:=min x y)
  intro t ht
  rcases le_total x y with hxy|hxy
  · rw [min_eq_left hxy] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hfar
    obtain ⟨p,hp,hp'⟩ := (ev_lo h0').1 t ht.1
    obtain ⟨q,hq,hq'⟩ := (ev_hi h1').2 t (by linarith [ht.2])
    obtain ⟨r,hr,he⟩ := isPreconnected_Ioo.intermediate_value hp hq hf ⟨hp'.le,hq'.le⟩
    exact ⟨r,⟨hr,mem_univ _⟩,he⟩
  · rw [min_eq_right hxy] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hfar
    obtain ⟨p,hp,hp'⟩ := (ev_hi h1').1 t ht.1
    obtain ⟨q,hq,hq'⟩ := (ev_lo h0').2 t (by linarith [ht.2])
    obtain ⟨r,hr,he⟩ := isPreconnected_Ioo.intermediate_value hp hq hf ⟨hp'.le,hq'.le⟩
    exact ⟨r,⟨hr,mem_univ _⟩,he⟩

/-- Physical same-end far-turn width; actual arbitrary smooth proper
families are allowed, with exact projected lift and genuine length. -/
theorem physical_peripheral_far_width {h : ℝ} {Y : Set ℂ} {P : ℂ→ℂ}
    (A : AnnularStripCover h Y P) (Γ : Set (Curve FarI ℂ))
    (hΓ : ∀ γ∈Γ,∃ (f : ℝ→ℂ) (fd : DifferentiableOn ℝ f FarI) (fm : MapsTo f FarI (verticalStrip h)),
      γ=smoothCurve (P ∘ f) (A.holo.continuousOn.comp fd.continuousOn fm) ∧
      ∃ x y : ℝ,1≤|x-y| ∧ Tendsto f (𝓝[>] 0) (𝓝 ((x:ℂ)*Complex.I)) ∧
      Tendsto f (𝓝[<] 1) (𝓝 ((y:ℂ)*Complex.I))) :
    width volume Γ≤ENNReal.ofReal h := by
  obtain ⟨Q,Qd,Qm,Qne,Qp⟩ := peripheral_descended_immersion A
  let U := roundAnnulus h
  have hU : IsOpen U := round_annulus_open h
  have : PolishSpace U := hU.polishSpace
  let p : U→ℂ := fun z=>Q z
  have hp : Continuous p := continuousOn_iff_continuous_restrict.1 Qd.continuousOn
  have hl := actual_holomorphic_local_inj hU Qd Qne
  have Econt : Continuous annularExp := by unfold annularExp; fun_prop
  let Γ' : Set (Curve FarI U) := {β|∃ (f : ℝ→ℂ) (fd : DifferentiableOn ℝ f FarI) (fm : MapsTo f FarI (verticalStrip h)),
    β=smoothCurveIn (annularExp ∘ f) (Econt.comp_continuousOn fd.continuousOn) (fun t ht=>annularExp_maps (fm ht)) ∧
    ∃ x y : ℝ,1≤|x-y| ∧ Tendsto f (𝓝[>] 0) (𝓝 ((x:ℂ)*Complex.I)) ∧ Tendsto f (𝓝[<] 1) (𝓝 ((y:ℂ)*Complex.I))}
  refine (actual_holomorphic_overflow_width hU Qd hp hl Γ Γ' ?_).trans ?_
  · intro γ hγ
    obtain ⟨f,fd,fm,hγ',x,y,hfar,h0,h1⟩ := hΓ γ hγ
    let g := annularExp ∘ f
    have gd : DifferentiableOn ℝ g FarI := ((show Differentiable ℂ annularExp from fun z=>(annularExp_deriv z).differentiableAt).differentiableOn.restrictScalars ℝ).comp fd (mapsTo_univ _ _)
    have gm : MapsTo g FarI U := fun t ht=>annularExp_maps (fm ht)
    refine ⟨smoothCurveIn g gd.continuousOn gm,⟨f,fd,fm,rfl,x,y,hfar,h0,h1⟩,?_⟩
    rw [smooth_projection_scale hU Qd hp gd gm,hγ']
    have he : EqOn (P ∘ f) (Q ∘ g) FarI := fun t ht=>(Qp _ (fm ht)).symm
    rw [smoothCurve_eqOn (hf:=Qd.continuousOn.comp gd.continuousOn gm) he]
    exact ⟨ContinuousMap.id _,by simp⟩
  let ρ : U→ℝ≥0∞ := fun z=>peripheralDensity z
  have ha : admissible Γ' ρ := by
    refine ⟨peripheralDensity_meas.comp measurable_subtype_coe,?_⟩
    intro β hβ
    obtain ⟨f,fd,fm,rfl,x,y,hfar,h0,h1⟩ := hβ
    change 1≤length (smoothCurve (annularExp ∘ f) (Econt.comp_continuousOn fd.continuousOn)) peripheralDensity
    rw [peripheral_flat_length fd]
    exact peripheral_far_length fd hfar h0 h1
  refine (width_le_area (ν:=physicalArea U) ha).trans_eq ?_
  change (∫⁻ z : U,(peripheralDensity z)^2 ∂volume.comap Subtype.val)=ENNReal.ofReal h
  rw [lintegral_subtype_comap hU.measurableSet (fun z=>(peripheralDensity z)^2)]
  exact peripheral_metric_area A.pos

end GeneralMultibrot.CanonicalIdeal
