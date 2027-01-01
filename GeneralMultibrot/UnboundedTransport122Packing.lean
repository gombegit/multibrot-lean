/- Degree-neutral disk area packing in Kurik Transport122 §1,
commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
Use the checked univalent area result in SatelliteChainArea. -/
module
public import GeneralMultibrot.SatelliteChainArea
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal
open GeneralMultibrot.SatelliteChainArea
namespace GeneralMultibrot.UnboundedTransport122Packing
set_option maxHeartbeats 1500000

lemma lint_aux {R : ℝ} (h0 : 0 < R) (hR1 : R < 1) :
    ∫⁻ t in Ioo 0 R, ENNReal.ofReal (1 / (1 - t) ^ 2) = ENNReal.ofReal (1 / (1 - R) - 1) := by
  have hderiv : ∀ t ∈ uIcc 0 R, HasDerivAt (fun t : ℝ => (1 - t)⁻¹) (1 / (1 - t) ^ 2) t := fun t ht => by
    rw [uIcc_of_le h0.le] at ht
    have h1 : (1 - t) ≠ 0 := by linarith [ht.2]
    have h2 := ((hasDerivAt_id' t).const_sub 1).inv h1
    rw [neg_neg] at h2
    exact h2
  have hcont : ContinuousOn (fun t : ℝ => 1 / (1 - t) ^ 2) (Icc 0 R) := by
    intro t ht
    have h1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h2 : ContinuousAt (fun t : ℝ => (1 - t) ^ 2) t := by fun_prop
    exact (ContinuousAt.div (continuousAt_const (y := (1 : ℝ))) h2 (pow_ne_zero 2 h1)).continuousWithinAt
  have hii : IntervalIntegrable (fun t : ℝ => 1 / (1 - t) ^ 2) volume 0 R := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le h0.le]
  have hi : ∫ t in (0 : ℝ)..R, 1 / (1 - t) ^ 2 = (1 - R)⁻¹ - (1 - 0)⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => (1 - t)⁻¹) (f' := fun t : ℝ => 1 / (1 - t) ^ 2) hderiv hii
  rw [← ofReal_integral_eq_lintegral_ofReal ((hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (Eventually.of_forall fun t => by positivity), ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h0.le, hi]
  simp

/-- The hyperbolic area of `|u| < R` is at most `C / (1 - R)`. -/
lemma lintegral_disk_le {R : ℝ} (hR1 : R < 1) :
    ∫⁻ u in ball (0 : ℂ) R, ENNReal.ofReal (1 / (1 - ‖u‖) ^ 2) ≤ ENNReal.ofReal (2 * π / (1 - R)) := by
  rcases le_or_gt R 0 with h0 | h0
  · rw [ball_eq_empty.2 h0]; simp
  have hpol := Complex.lintegral_comp_polarCoord_symm ((ball (0 : ℂ) R).indicator fun u => ENNReal.ofReal (1 / (1 - ‖u‖) ^ 2))
  rw [lintegral_indicator measurableSet_ball] at hpol
  rw [← hpol, polarCoord_target]
  have hle : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 •
      (ball (0 : ℂ) R).indicator (fun u => ENNReal.ofReal (1 / (1 - ‖u‖) ^ 2)) (Complex.polarCoord.symm p) ≤
      (Ioo (0 : ℝ) R ×ˢ Ioo (-π) π).indicator (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (1 - p.1) ^ 2)) p := fun p hp => by
    have hp1 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    by_cases h : p.1 < R
    · have hm : p ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-π) π := ⟨⟨hp1, h⟩, hp.2⟩
      rw [indicator_of_mem (by rw [mem_ball_zero_iff, hn]; exact h), indicator_of_mem hm, hn, smul_eq_mul]
      exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (by linarith))
    · rw [indicator_of_notMem (by rw [mem_ball_zero_iff, hn]; exact h)]; simp
  refine (setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) hle).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  rw [lintegral_mul_const _ (by fun_prop), sub_neg_eq_add, ← two_mul, lint_aux h0 hR1, ← ENNReal.ofReal_mul (by
    rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 < 1 - R := by linarith
  have h4 : 2 * π / (1 - R) = 1 / (1 - R) * (2 * π) := by ring
  rw [h4]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **Packing**: `m` disjoint univalent images in `|u| < R` whose hyperbolic size is at least `d`. -/
theorem packing {R K d : ℝ} (hR1 : R < 1) (hK : 0 < K) (hd : 0 ≤ d) {m : ℕ} {g : Fin m → ℂ → ℂ}
    (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) (hi : ∀ j, InjOn (g j) (ball 0 1))
    (hR : ∀ j, MapsTo (g j) (ball 0 1) (ball 0 R)) (hdis : ∀ i j, i ≠ j → Disjoint (g i '' ball 0 1) (g j '' ball 0 1))
    (hcmp : ∀ j, ∀ u ∈ ball (0 : ℂ) 1, 1 - ‖g j u‖ ≤ K * (1 - ‖g j 0‖)) (hder : ∀ j, d * (1 - ‖g j 0‖) ≤ ‖deriv (g j) 0‖) :
    m * (d ^ 2 / K ^ 2) ≤ 2 / (1 - R) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hO : ∀ j, MeasurableSet (g j '' ball 0 1) := fun j =>
    (Unif.mk (hg j) (hi j) rfl rfl).measurable
  have h1 : ∀ j, ENNReal.ofReal (π * (d ^ 2 / K ^ 2)) ≤ ∫⁻ u in g j '' ball 0 1, ENNReal.ofReal (1 / (1 - ‖u‖) ^ 2) := fun j => by
    have hw : 0 < 1 - ‖g j 0‖ := by have := mem_ball_zero_iff.1 (hR j h0); linarith
    have a1 := (Unif.mk (hg j) (hi j) rfl rfl : Unif (g j) (g j '' ball 0 1) (g j 0)).area
    calc ENNReal.ofReal (π * (d ^ 2 / K ^ 2))
        ≤ ENNReal.ofReal (1 / (K * (1 - ‖g j 0‖)) ^ 2) * ENNReal.ofReal (π * ‖deriv (g j) 0‖ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : (d * (1 - ‖g j 0‖)) ^ 2 ≤ ‖deriv (g j) 0‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hder j) 2
          calc π * (d ^ 2 / K ^ 2) = 1 / (K * (1 - ‖g j 0‖)) ^ 2 * (π * (d * (1 - ‖g j 0‖)) ^ 2) := by field_simp
            _ ≤ _ := by gcongr
      _ ≤ ENNReal.ofReal (1 / (K * (1 - ‖g j 0‖)) ^ 2) * volume (g j '' ball 0 1) := by gcongr
      _ = ∫⁻ _ in g j '' ball 0 1, ENNReal.ofReal (1 / (K * (1 - ‖g j 0‖)) ^ 2) := by rw [setLIntegral_const]
      _ ≤ _ := by
          refine setLIntegral_mono' (hO j) ?_
          rintro _ ⟨u, hu, rfl⟩
          have h2 := hcmp j u hu
          have h3 : 0 < 1 - ‖g j u‖ := by have := mem_ball_zero_iff.1 (hR j hu); linarith
          refine ENNReal.ofReal_le_ofReal ?_
          gcongr
  have h2 : ∑ j, ∫⁻ u in g j '' ball 0 1, ENNReal.ofReal (1 / (1 - ‖u‖) ^ 2) ≤ ENNReal.ofReal (2 * π / (1 - R)) := by
    rw [← tsum_fintype (L := .unconditional _), ← lintegral_iUnion hO (fun i j hij => hdis i j hij)]
    exact (lintegral_mono_set (iUnion_subset fun j => (hR j).image_subset)).trans (lintegral_disk_le hR1)
  have h3 := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j).trans h2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by have : 0 < 1 - R := by linarith
                                     positivity)] at h3
  have h4 : π * (m * (d ^ 2 / K ^ 2)) ≤ π * (2 / (1 - R)) := by
    calc _ = m * (π * (d ^ 2 / K ^ 2)) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 Real.pi_pos

end GeneralMultibrot.UnboundedTransport122Packing
