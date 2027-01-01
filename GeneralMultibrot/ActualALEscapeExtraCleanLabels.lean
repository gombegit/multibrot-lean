/- A new exact regular-atlas null set on each actual chart can be
intersected with the existing puncture/Sard clean escape labels.
No mass is lost in the original finite transverse measure. -/
module
public import GeneralMultibrot.ActualALEscapeCleanLabels
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
namespace GeneralMultibrot.ActualALEscapeExtraCleanLabels
set_option maxHeartbeats 700000
theorem actual_extra_clean_labels {m:ℕ}{X:Fin m→ℝ}
    (S:Set (Fin m×ℝ))(hS:MeasurableSet S)
    (N:Fin m→Set ℝ)(hNm:∀i,MeasurableSet (N i))(hN:∀i,volume (N i)=0):
    ∃S':Set (Fin m×ℝ),MeasurableSet S'∧S'⊆S∧lm X S'=lm X S∧
      ∀z∈S',z.2∉N z.1:=by
  let B₀:Set (Fin m×ℝ):={z|z.2∈N z.1}
  have hBm:MeasurableSet B₀:=by
    rw[show B₀=⋃i:Fin m,({i}:Set (Fin m))×ˢN i by ext z;simp[B₀]]
    exact MeasurableSet.iUnion fun i=>(measurableSet_singleton i).prod (hNm i)
  have hB:lm X B₀=0:=by
    rw[lm_apply hBm]
    apply Finset.sum_eq_zero
    intro i hi
    exact measure_mono_null inter_subset_left (hN i)
  let S':=S\B₀
  have hAE:∀ᵐ z ∂lm X,z∉B₀:=ae_iff.2 (by simpa only[not_not,Set.setOf_mem_eq] using hB)
  have hMass:lm X S'=lm X S:=by
    apply measure_congr
    filter_upwards[hAE] with z hz
    simp[S',hz]
  exact ⟨S',hS.diff hBm,diff_subset,hMass,fun z hz=>hz.2⟩
end GeneralMultibrot.ActualALEscapeExtraCleanLabels
