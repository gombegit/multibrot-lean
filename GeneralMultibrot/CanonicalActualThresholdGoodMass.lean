/-
Private general-degree Multibrot AL9.2/10.1. Actual good and
exceptional leaves need not be measurable. The measurable set
used by length-area is built from the genuine lifted flow length
threshold INSIDE the actual measurable set of all star leaves.
The cost of the discarded small corner-family is explicit.
-/
module
public import GeneralMultibrot.CanonicalActualMeasuredDefect

@[expose] public section
open Set Filter Topology Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.FoliatedRectangleFlow.Flow
variable {Λ Y:Type*}[MeasurableSpace Λ][MeasurableSpace Y]
variable {μ:Measure Λ}{A:Measure Y}{κ:ℝ≥0∞}(F:Flow μ A κ)
set_option maxHeartbeats 1200000

/-- Subadditivity for arbitrary nonmeasurable exceptional families
in the true finite transverse measure. -/
theorem actual_real_mass_cover [IsFiniteMeasure μ] {A B C:Set Λ}(h:A⊆B∪C):
    (μ A).toReal≤(μ B).toReal+(μ C).toReal:=by
  have hm:=ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top μ B,measure_ne_top μ C⟩)
    ((measure_mono h).trans (measure_union_le B C))
  rwa [ENNReal.toReal_add (measure_ne_top μ B) (measure_ne_top μ C)] at hm

/-- Actual two-visit defect on a possibly nonmeasurable subset of
good leaves. Every lost corner path is paid for only by its true
outer mass, not by assuming the good leaf subset is measurable. -/
theorem actual_good_two_visit_defect [IsFiniteMeasure μ]
    {ρ:Y→ℝ≥0∞}(hρ:Measurable ρ){S G E B:Set Λ}(hS:MeasurableSet S)(hG:G⊆S)(hE:E⊆G)
    {X:ℝ≥0∞}(hX:X≠⊤)(hA:κ*∫⁻z,ρ z^2 ∂A≤X)
    (hOne:∀l∈G\B,1≤F.len ρ l (Ioo 0 1))(hTwo:∀l∈E\B,2≤F.len ρ l (Ioo 0 1)):
    2*(μ E).toReal≤X.toReal-(μ G).toReal+3*(μ B).toReal:=by
  let T:Set Λ:=S∩{l|1≤F.len ρ l (Ioo 0 1)}
  have hT:MeasurableSet T:=hS.inter (measurableSet_le measurable_const (F.measurable_full_length hρ))
  have hGT:G⊆T∪B:=by
    intro l hl
    by_cases hb:l∈B
    · exact Or.inr hb
    · exact Or.inl ⟨hG hl,hOne l ⟨hl,hb⟩⟩
  have hET:E\B⊆T:=fun l hl=>⟨hG (hE hl.1),hOne l ⟨hE hl.1,hl.2⟩⟩
  have hLoss:=F.actual_multiple_visit_mass_defect hρ hT hET hX hA (fun l hl=>hl.2) hTwo
  have hg:=actual_real_mass_cover (μ:=μ) hGT
  have he:=actual_real_mass_cover (μ:=μ) (show E⊆(E\B)∪B from fun l hl=>by by_cases hb:l∈B;exact Or.inr hb;exact Or.inl ⟨hl,hb⟩)
  linarith

/-- Actual weighted excursion defect on an arbitrary subset of
the good leaves. An exact disjoint physical density from a local
S4 count is all that is needed; no assumption on measurable good
leaf or excursion families, no global-period factor. -/
theorem actual_good_excursion_defect [IsFiniteMeasure μ]
    {ρ σ:Y→ℝ≥0∞}(hρ:Measurable ρ)(hσ:Measurable σ)
    {θ:ℝ≥0∞}(hθ:θ≠⊤)(hd:∀z,ρ z=0∨σ z=0)
    {S G E B:Set Λ}(hS:MeasurableSet S)(hG:G⊆S)(hE:E⊆G)
    {X D:ℝ≥0∞}(hX:X≠⊤)(hD:D≠⊤)
    (hA:κ*∫⁻z,ρ z^2 ∂A≤X)(hD':κ*∫⁻z,σ z^2 ∂A≤D)
    (hOne:∀l∈G\B,1≤F.len ρ l (Ioo 0 1))(hExc:∀l∈E\B,1≤F.len σ l (Ioo 0 1)):
    2*θ.toReal*(μ E).toReal≤X.toReal-(μ G).toReal+θ.toReal^2*D.toReal+(1+2*θ.toReal)*(μ B).toReal:=by
  let T:Set Λ:=S∩{l|1≤F.len ρ l (Ioo 0 1)}
  have hT:MeasurableSet T:=hS.inter (measurableSet_le measurable_const (F.measurable_full_length hρ))
  have hGT:G⊆T∪B:=by
    intro l hl
    by_cases hb:l∈B
    · exact Or.inr hb
    · exact Or.inl ⟨hG hl,hOne l ⟨hl,hb⟩⟩
  have hET:E\B⊆T:=fun l hl=>⟨hG (hE hl.1),hOne l ⟨hE hl.1,hl.2⟩⟩
  have hLoss:=F.actual_excursion_mass_defect hρ hσ hθ hd hT hET hX hD hA hD' (fun l hl=>hl.2) hExc
  have hg:=actual_real_mass_cover (μ:=μ) hGT
  have he:=actual_real_mass_cover (μ:=μ) (show E⊆(E\B)∪B from fun l hl=>by by_cases hb:l∈B;exact Or.inr hb;exact Or.inl ⟨hl,hb⟩)
  have hMul:=mul_le_mul_of_nonneg_left he (show 0≤2*θ.toReal by positivity)
  nlinarith

end GeneralMultibrot.FoliatedRectangleFlow.Flow
