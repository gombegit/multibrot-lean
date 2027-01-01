/-
Private general-degree Multibrot. Kurik pinned AL-proof.md §§9.2
and 10.1. The width-alignment measure defect from the genuine
variable-length physical flow is now expressed in real finite
transverse masses, including a possibly nonmeasurable exceptional
family and the case of zero good mass. No assumption of the desired
defect is made.
-/
module
public import GeneralMultibrot.CanonicalMeasuredLengthArea
public import GeneralMultibrot.CanonicalMeasuredFamily

@[expose] public section
open Set Filter Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.FoliatedRectangleFlow.Flow
variable {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y]
variable {μ : Measure Λ} {A : Measure Y} {κ : ℝ≥0∞} (F : Flow μ A κ)

/-- Cancellation in genuinely finite transverse mass including the
zero-mass case. This is the precise loss formula used in AL9.2/10.1. -/
theorem threshold_mass_defect [IsFiniteMeasure μ] {S E : Set Λ} (hES : E⊆S)
    {θ X : ℝ≥0∞} (hθ : θ≠⊤) (hX : X≠⊤)
    (h : (μ S+θ*μ E)^2≤μ S*X) :
    2*θ.toReal*(μ E).toReal≤X.toReal-(μ S).toReal := by
  by_cases hz : μ S=0
  · have hE : μ E=0 := measure_mono_null hES hz
    simp [hz,hE]
  have hs : μ S≠⊤ := measure_ne_top _ _
  have he : μ E≠⊤ := measure_ne_top _ _
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hs hX) h
  rw [ENNReal.toReal_pow,ENNReal.toReal_add hs (ENNReal.mul_ne_top hθ he),
    ENNReal.toReal_mul,ENNReal.toReal_mul] at hReal
  have hPos : 0<(μ S).toReal := ENNReal.toReal_pos hz hs
  apply le_of_mul_le_mul_left ?_ hPos
  nlinarith [sq_nonneg (θ.toReal*(μ E).toReal)]

/-- AL9.2: actual multiply visiting leaves have real mass at most
half the unused area budget. -/
theorem actual_multiple_visit_mass_defect [IsFiniteMeasure μ] {ρ:Y→ℝ≥0∞}
    (hρ : Measurable ρ) {S E : Set Λ} (hS : MeasurableSet S) (hES:E⊆S)
    {X : ℝ≥0∞} (hX:X≠⊤)
    (hArea:κ*∫⁻ y,ρ y^2 ∂A≤X)
    (hl:∀ l∈S,1≤F.len ρ l (Ioo 0 1))
    (he:∀ l∈E,2≤F.len ρ l (Ioo 0 1)) :
    2*(μ E).toReal≤X.toReal-(μ S).toReal := by
  have h := F.threshold_length_area hρ hS hES (θ:=(1:ℝ≥0∞)) hl
    (fun l hle=>by simpa [one_add_one_eq_two] using he l hle)
  have h' : (μ S+1*μ E)^2≤μ S*X := h.trans (by gcongr)
  have h'' := threshold_mass_defect hES (θ:=(1:ℝ≥0∞)) ENNReal.one_ne_top hX h'
  simpa using h''

/-- AL10.1: measured excursion length on physical disjoint support
with θ>0 yields the exact real loss from the original actual area
and the weighted auxiliary actual area. -/
theorem actual_excursion_mass_defect [IsFiniteMeasure μ] {ρ σ : Y→ℝ≥0∞}
    (hρ:Measurable ρ) (hσ:Measurable σ) {θ : ℝ≥0∞} (hθ:θ≠⊤)
    (hd:∀ w,ρ w=0∨σ w=0) {S E:Set Λ} (hS:MeasurableSet S) (hES:E⊆S)
    {X D:ℝ≥0∞} (hX:X≠⊤) (hD:D≠⊤)
    (hρA:κ*∫⁻ y,ρ y^2 ∂A≤X)
    (hσA:κ*∫⁻ y,σ y^2 ∂A≤D)
    (hl:∀ l∈S,1≤F.len ρ l (Ioo 0 1))
    (he:∀ l∈E,1≤F.len σ l (Ioo 0 1)) :
    2*θ.toReal*(μ E).toReal≤X.toReal-(μ S).toReal+(θ.toReal)^2*D.toReal := by
  have hh := F.weighted_excursion_area hρ hσ θ hd hS hES hl he
  have hArea : κ*((∫⁻ w,ρ w^2 ∂A)+θ^2*∫⁻ w,σ w^2 ∂A)≤X+θ^2*D := by
    rw [mul_add,mul_left_comm κ]
    gcongr
  have h' : (μ S+θ*μ E)^2≤μ S*(X+θ^2*D) := hh.trans (by gcongr)
  have hf : θ^2*D≠⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hθ) hD
  have hReal := threshold_mass_defect hES hθ (ENNReal.add_ne_top.2 ⟨hX,hf⟩) h'
  rw [ENNReal.toReal_add hX hf,ENNReal.toReal_mul,ENNReal.toReal_pow] at hReal
  linarith

end GeneralMultibrot.FoliatedRectangleFlow.Flow
