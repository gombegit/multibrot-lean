/-
Private general-degree Multibrot. Kurik pinned AL-proof.md §§8.1,
8.2, 9.2, 10.1. Assemble genuine per-rectangle/per-star test
densities on the actual measured flow, with exact pointwise
support containment and total area bound. Distinct disjoint
leaf-height pieces contribute their actual physical lengths.
This proves the outer repeated-star mass inequality and the
inner multiple-visit defect directly from true measured
segments; no scalar approximation of the flow is assumed.
-/
module
public import GeneralMultibrot.CanonicalActualMeasuredDefect

@[expose] public section
open Set Filter Function MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace GeneralMultibrot.FoliatedRectangleFlow.Flow
variable {Λ Y:Type*} [MeasurableSpace Λ] [MeasurableSpace Y]
variable {μ:Measure Λ} {A:Measure Y} {κ:ℝ≥0∞} (F:Flow μ A κ)

/-- The exact square-sum majorant of actual physical star
densities; it retains support in the union of their true
supports, so a separately weighted disjoint star vanishes
off its actual physical part. -/
def accumulatedStarMetric {m:ℕ} (ρ:Fin m→Y→ℝ≥0∞) (z:Y) : ℝ≥0∞ :=
  (∑ i,ρ i z^2)^(1/2:ℝ)

theorem accumulated_star_metric_meas {m:ℕ} (ρ:Fin m→Y→ℝ≥0∞)
    (hρ:∀ i,Measurable (ρ i)) : Measurable (accumulatedStarMetric ρ) :=
  (Finset.measurable_fun_sum Finset.univ fun i _=>(hρ i).pow_const 2).pow_const _

theorem accumulated_star_metric_area {m:ℕ} (ρ:Fin m→Y→ℝ≥0∞)
    (hρ:∀ i,Measurable (ρ i)) :
    (∫⁻ z,(accumulatedStarMetric ρ z)^2 ∂A)=∑ i,∫⁻ z,(ρ i z)^2 ∂A := by
  have hSquare (z:Y) : (accumulatedStarMetric ρ z)^2=∑ i,ρ i z^2 := by
    unfold accumulatedStarMetric
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul];norm_num
  simp_rw [hSquare]
  exact lintegral_finsetSum _ (fun i _=>(hρ i).pow_const 2)

theorem accumulated_star_metric_dominates {m:ℕ} (ρ:Fin m→Y→ℝ≥0∞)
    (i:Fin m) (z:Y) : ρ i z≤accumulatedStarMetric ρ z := by
  calc
    ρ i z=(ρ i z^2)^(1/2:ℝ) := by rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul];norm_num
    _≤_:=ENNReal.rpow_le_rpow
      (Finset.single_le_sum (f:=fun i=>ρ i z^2) (fun _ _=>bot_le) (Finset.mem_univ i)) (by norm_num)

theorem accumulated_star_metric_zero_outside {m:ℕ} (ρ:Fin m→Y→ℝ≥0∞)
    (U:Fin m→Set Y) (hρ:∀ i z,z∉U i→ρ i z=0) :
    ∀ z,z∉⋃ i,U i→accumulatedStarMetric ρ z=0 := by
  intro z hz
  unfold accumulatedStarMetric
  have h : ∑ i,ρ i z^2=0 := Finset.sum_eq_zero fun i _=>by
    rw [hρ i z (fun hi=>hz (mem_iUnion.mpr ⟨i,hi⟩))];norm_num
  rw [h];norm_num

/-- Exact sum of true physical lengths for disjoint actual
leaf-height segments. Even repeated visits to the same star
metric count separately if their actual parameter portions
are disjoint. No measurability of the selected leaf family. -/
theorem actual_disjoint_segment_length_bound {m:ℕ} (ρ:Y→ℝ≥0∞)
    (ell:Λ) (J:Fin m→Set ℝ) (hJ:∀ i,MeasurableSet (J i))
    (hDis:Pairwise fun i j:Fin m=>Disjoint (J i) (J j))
    (hSub:∀ i,J i⊆Ioo 0 1)
    (hLen:∀ i,1≤F.len ρ ell (J i)) :
    (m:ℝ≥0∞)≤F.len ρ ell (Ioo 0 1) := by
  calc
    (m:ℝ≥0∞)=∑ _i:Fin m,1 := by simp
    _≤∑ i:Fin m,F.len ρ ell (J i):=Finset.sum_le_sum (fun i _=>hLen i)
    _≤_:=F.sum_len_le Finset.univ (fun i _=>hJ i) (fun i _ j _ hn=>hDis hn) (fun i _=>hSub i)

/-- AL8.2 for the actual full physical flow: at least m
genuine distinct star visits with disjoint leaf-height pieces
and true unit lengths in their physical densities force
m² times outer mass to be bounded by the sum of the physical
area budgets (with the actual distortion κ). -/
theorem actual_many_star_visit_mass [SFinite μ] {m:ℕ}
    (ρ:Fin m→Y→ℝ≥0∞) (hρ:∀ i,Measurable (ρ i)) {E:Set Λ}
    (hVisit:∀ ell∈E,∃ J:Fin m→Set ℝ,
      (∀ i,MeasurableSet (J i))∧
      (Pairwise fun i j:Fin m=>Disjoint (J i) (J j))∧
      (∀ i,J i⊆Ioo 0 1)∧∀ i,1≤F.len (ρ i) ell (J i)) :
    (m:ℝ≥0∞)^2*μ E≤κ*(∑ i,∫⁻ z,(ρ i z)^2 ∂A) := by
  let r:=accumulatedStarMetric ρ
  have hlen (ell:Λ) (he:ell∈E) : (m:ℝ≥0∞)≤F.len r ell (Ioo 0 1) := by
    obtain ⟨J,hJ,hDis,hSub,hLen⟩:=hVisit ell he
    exact F.actual_disjoint_segment_length_bound r ell J hJ hDis hSub
      (fun i=>(hLen i).trans (F.len_mono (accumulated_star_metric_dominates ρ i)))
  have h:=F.length_area (accumulated_star_metric_meas ρ hρ) hlen
  rw [accumulated_star_metric_area ρ hρ] at h
  exact h

/-- AL9.2 in actual physical terms: if each good leaf has a unit
length in a measurable physical segment, and a selected
exceptional leaf has two disjoint true unit-length segments in
the same metric, the exact two-visit mass defect follows.
This removes any separate assumed whole-leaf threshold. -/
theorem actual_two_visit_segments_defect [IsFiniteMeasure μ]
    {ρ:Y→ℝ≥0∞} (hρ:Measurable ρ) {S E:Set Λ} (hS:MeasurableSet S) (hES:E⊆S)
    {X:ℝ≥0∞} (hX:X≠⊤) (hArea:κ*∫⁻ z,ρ z^2 ∂A≤X)
    (hOne:∀ ell∈S,∃ J:Set ℝ,J⊆Ioo 0 1∧1≤F.len ρ ell J)
    (hTwo:∀ ell∈E,∃ J:Fin 2→Set ℝ,
      (∀ i,MeasurableSet (J i))∧
      (Pairwise fun i j:Fin 2=>Disjoint (J i) (J j))∧
      (∀ i,J i⊆Ioo 0 1)∧∀ i,1≤F.len ρ ell (J i)) :
    2*(μ E).toReal≤X.toReal-(μ S).toReal := by
  apply F.actual_multiple_visit_mass_defect hρ hS hES hX hArea
  · intro ell he
    obtain ⟨J,hSub,hLen⟩:=hOne ell he
    exact hLen.trans (F.len_mono_set hSub)
  · intro ell he
    obtain ⟨J,hJ,hDis,hSub,hLen⟩:=hTwo ell he
    exact F.actual_disjoint_segment_length_bound ρ ell J hJ hDis hSub hLen

end GeneralMultibrot.FoliatedRectangleFlow.Flow
