/-
Private general-degree Multibrot. The actual positive-time
canonical measured leaf, with its TRUE derivative speed measure,
is a physical path. Any physical width upper bound for an
arbitrary family containing those actual curves bounds their
outer transverse mass. This is direct actual length-area, no
measurability of the selected exceptional leaves and no
spurious boundary extension.
-/
module
public import GeneralMultibrot.CanonicalActualMeasuredDefect
public import GeneralMultibrot.ParametricWidth

@[expose] public section
open Set Filter Topology Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.FoliatedRectangleFlow.Flow
open GeneralMultibrot.ParametricWidth
local notation "I" => Ioo (0:ℝ) 1

variable {Λ Y:Type*} [MeasurableSpace Λ] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable {μ:Measure Λ} {A:Measure Y} {κ:ℝ≥0∞} (F:Flow μ A κ)

/-- Literal positive-time physical flow curve, with the speed
measure on the actual open height interval. -/
def actualFlowCurve (ell:Λ) (γ:C(I,Y)) : Curve I Y :=
  ⟨γ,(volume.comap (Subtype.val:I→ℝ)).withDensity (fun t=>F.speed (ell,t))⟩

/-- Exact equality of physical curve length and measured flow
length on the actual open parameter interval. -/
theorem actualFlowCurve_length (ell:Λ) (γ:C(I,Y))
    (hγ:∀ t:I,γ t=F.pos (ell,t)) {ρ:Y→ℝ≥0∞} (hρ:Measurable ρ) :
    length (F.actualFlowCurve ell γ) ρ=F.len ρ ell I := by
  have hs:Measurable (fun t:I=>F.speed (ell,t)):=
    F.speed_meas.comp (measurable_const.prodMk measurable_subtype_coe)
  have hp:Measurable (fun t:I=>ρ (γ t)):=hρ.comp γ.continuous.measurable
  unfold length actualFlowCurve len
  change (∫⁻ t:I,ρ (γ t) ∂(volume.comap Subtype.val).withDensity (fun t=>F.speed (ell,t)))=
    ∫⁻ t in I,ρ (F.pos (ell,t))*F.speed (ell,t)
  rw [lintegral_withDensity_eq_lintegral_mul _ hs hp]
  have he : (fun t:I=>F.speed (ell,t)*ρ (γ t))=(fun t:I=>ρ (F.pos (ell,t))*F.speed (ell,t)) := by
    funext t;rw [hγ,mul_comm]
  change (∫⁻ t:I,F.speed (ell,t)*ρ (γ t) ∂volume.comap Subtype.val)=∫⁻ t in I,ρ (F.pos (ell,t))*F.speed (ell,t)
  rw [he]
  exact lintegral_subtype_comap (μ:=volume) measurableSet_Ioo (fun t:ℝ=>ρ (F.pos (ell,t))*F.speed (ell,t))

/-- Genuine transverse mass ≤ physical width of any family
containing the exact actual unit-distortion flow leaf curves.
Arbitrary nonmeasurable subsets E are allowed. -/
theorem actual_leaf_mass_le_width [SFinite μ] (F₀:Flow μ A 1)
    (E:Set Λ) (Γ:Set (Curve I Y))
    (hCurve:∀ ell∈E,∃ γ:C(I,Y),(∀ t:I,γ t=F₀.pos (ell,t))∧F₀.actualFlowCurve ell γ∈Γ) :
    μ E≤width A Γ := by
  unfold width
  refine le_iInf fun ρ=>?_
  have hOne:∀ ell∈E,1≤F₀.len ρ.1 ell I := by
    intro ell he
    obtain ⟨γ,hγ,hΓ⟩:=hCurve ell he
    rw [←F₀.actualFlowCurve_length ell γ hγ ρ.2.1]
    exact ρ.2.2 _ hΓ
  have h:=F₀.length_area ρ.2.1 hOne
  simpa using h

end GeneralMultibrot.FoliatedRectangleFlow.Flow
