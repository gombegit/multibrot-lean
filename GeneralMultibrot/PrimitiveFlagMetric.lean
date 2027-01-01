/-
SPDX-License-Identifier: Apache-2.0
Finite sum-energy metric majorant from Kurik's AmpFinal.lean,
for the actual marked retained-walk flag bound.
-/
module
public import GeneralMultibrot.PrimitiveQuantitative

@[expose] public section
open Set MeasureTheory ENNReal
open scoped BigOperators Classical
namespace GeneralMultibrot.PrimitiveFlagMetric
noncomputable section
set_option maxHeartbeats 5000000
lemma exists_sup_metric {Y ι : Type*} [MeasurableSpace Y] {A : Measure Y} (s : Finset ι) (ρ : ι → Y → ℝ≥0∞)
    (hρ : ∀ i ∈ s, Measurable (ρ i)) (b : ι → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i)
    (h : ∀ i ∈ s, ∫⁻ y, ρ i y ^ 2 ∂A ≤ ENNReal.ofReal (b i)) :
    ∃ ρ' : Y → ℝ≥0∞, Measurable ρ' ∧ ∫⁻ y, ρ' y ^ 2 ∂A ≤ ENNReal.ofReal (∑ i ∈ s, b i) ∧
      ∀ i ∈ s, ∀ y, ρ i y ≤ ρ' y := by
  refine ⟨fun y => (∑ i ∈ s, ρ i y ^ 2) ^ (1 / 2 : ℝ), ?_, ?_, fun i hi y => ?_⟩
  · exact (Finset.measurable_fun_sum s fun i hi => (hρ i hi).pow_const 2).pow_const _
  · have h1 : ∀ y, ((∑ i ∈ s, ρ i y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 = ∑ i ∈ s, ρ i y ^ 2 := fun y => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    simp only [h1]
    rw [lintegral_finsetSum' _ fun i hi => ((hρ i hi).pow_const 2).aemeasurable, ENNReal.ofReal_sum_of_nonneg hb]
    exact Finset.sum_le_sum h
  · calc ρ i y = (ρ i y ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow
          (Finset.single_le_sum (f := fun i => ρ i y ^ 2) (fun _ _ => bot_le) hi) (by norm_num)


end
end GeneralMultibrot.PrimitiveFlagMetric
