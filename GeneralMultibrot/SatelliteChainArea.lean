/- Adapted from Kaarel Kurik, mandelbrot-mlc, MLC/Shrink.lean, pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). -/
module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import GeneralMultibrot.UnboundedPLYCylinder
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
@[expose] public section
open Set Filter Topology MeasureTheory Metric Complex
open scoped ENNReal Real
namespace GeneralMultibrot.SatelliteChainArea
/-- `ψ` maps the unit disk conformally onto `H`, taking `0` to `a`; `‖deriv ψ 0‖` is the conformal
radius of `H` at `a`. -/
structure Unif (ψ : ℂ → ℂ) (H : Set ℂ) (a : ℂ) : Prop where
  diff : DifferentiableOn ℂ ψ (ball 0 1)
  inj : InjOn ψ (ball 0 1)
  image : ψ '' ball 0 1 = H
  zero : ψ 0 = a

/-- `|φ(0)|²` is at most the mean of `|φ|²` on circles, so `π |φ(0)|² ≤ ∫ |φ|²` over the unit disk. -/
lemma pi_mul_sq_le_lintegral {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1)) :
    ENNReal.ofReal (π * ‖φ 0‖ ^ 2) ≤ ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖φ z‖ ^ 2) := by
  have hcirc : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * π * ‖φ 0‖ ^ 2) ≤
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (‖φ (r * (Real.cos θ + Real.sin θ * I))‖ ^ 2) := by
    intro r hr
    have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 1 := by
      rw [abs_of_pos hr.1]; exact closedBall_subset_ball hr.2
    have hd : DiffContOnCl ℂ (fun z => φ z ^ 2) (ball 0 |r|) :=
      ((hφ.pow 2).mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
    have hav := hd.circleAverage
    have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ =>
      hsub (by simp [circleMap, abs_of_pos hr.1])
    have hcont : Continuous fun θ : ℝ => φ (circleMap 0 r θ) :=
      hφ.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem
    have hper : Function.Periodic (fun θ : ℝ => ‖φ (circleMap 0 r θ)‖ ^ 2) (2 * π) := fun θ => by
      simp only [periodic_circleMap 0 r θ]
    have h1 : 2 * π * ‖φ 0‖ ^ 2 ≤ ∫ θ in (-π)..π, ‖φ (circleMap 0 r θ)‖ ^ 2 := by
      have e : ∫ θ in (-π)..π, ‖φ (circleMap 0 r θ)‖ ^ 2
          = ∫ θ in (0 : ℝ)..2 * π, ‖φ (circleMap 0 r θ)‖ ^ 2 := by
        have := hper.intervalIntegral_add_eq (-π) 0
        rw [zero_add] at this
        rw [← this]; congr 1; ring
      rw [e]
      have h2 : ‖∫ θ in (0 : ℝ)..2 * π, φ (circleMap 0 r θ) ^ 2‖
          ≤ ∫ θ in (0 : ℝ)..2 * π, ‖φ (circleMap 0 r θ)‖ ^ 2 := by
        refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq ?_
        simp only [norm_pow]
      refine le_trans (le_of_eq ?_) h2
      rw [Real.circleAverage_def] at hav
      have h3 : ∫ θ in (0 : ℝ)..2 * π, φ (circleMap 0 r θ) ^ 2 = (2 * π : ℝ) • φ 0 ^ 2 := by
        rw [← hav, smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
      rw [h3, norm_smul, norm_pow, Real.norm_of_nonneg Real.two_pi_pos.le]
    refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
    have hint : Integrable (fun θ : ℝ => ‖φ (circleMap 0 r θ)‖ ^ 2)
        (volume.restrict (Ioc (-π) π)) := (hcont.norm.pow 2).integrableOn_Ioc
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (-π) π)] fun θ : ℝ => ‖φ (circleMap 0 r θ)‖ ^ 2 :=
      Eventually.of_forall fun θ => sq_nonneg _
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ofReal_integral_eq_lintegral_ofReal hint hnn, ← restrict_Ioo_eq_restrict_Ioc]
    refine lintegral_congr fun θ => ?_
    have e2 : circleMap 0 r θ = r * (Real.cos θ + Real.sin θ * I) := by
      simp [circleMap, Complex.exp_mul_I]
    rw [e2]
  -- polar coordinates
  have hpol := Complex.lintegral_comp_polarCoord_symm
    ((ball (0 : ℂ) 1).indicator fun z => ENNReal.ofReal (‖φ z‖ ^ 2))
  rw [lintegral_indicator measurableSet_ball] at hpol
  rw [← hpol]
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
    rw [polarCoord_target]; exact prod_mono Ioo_subset_Ioi_self subset_rfl
  refine le_trans ?_ (lintegral_mono_set hsub)
  have hpt : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p
      = p.1 * (Real.cos p.2 + Real.sin p.2 * I) := fun p => Complex.polarCoord_symm_apply p
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
      (ball (0 : ℂ) 1).indicator (fun z => ENNReal.ofReal (‖φ z‖ ^ 2)) (Complex.polarCoord.symm p))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
        ENNReal.ofReal (‖φ (p.1 * (Real.cos p.2 + Real.sin p.2 * I))‖ ^ 2))
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => φ (p.1 * (Real.cos p.2 + Real.sin p.2 * I)))
          (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) := by
        refine hφ.continuousOn.comp (by fun_prop) fun p hp => ?_
        rw [← hpt, mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
        exact hp.1.2
      have h2 : ContinuousOn (fun p : ℝ × ℝ => ENNReal.ofReal
          (p.1 * ‖φ (p.1 * (Real.cos p.2 + Real.sin p.2 * I))‖ ^ 2))
          (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) :=
        ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_fst.mul (h1.norm.pow 2))
      exact h2.congr fun p hp => (ENNReal.ofReal_mul hp.1.1.le).symm
    refine (hc.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rw [hpt, indicator_of_mem, smul_eq_mul]
    rw [← hpt, mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
    exact hp.1.2
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas]
  calc ENNReal.ofReal (π * ‖φ 0‖ ^ 2)
      = ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ENNReal.ofReal (2 * π * ‖φ 0‖ ^ 2) := by
        rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal,
          ← ENNReal.ofReal_mul]
        · congr 1
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
          simp; ring
        · exact setIntegral_nonneg measurableSet_Ioo fun r hr => hr.1.le
        · exact (continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hr.1.le
    _ ≤ _ := by
      refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
      calc _ ≤ ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal (‖φ (r * (Real.cos θ + Real.sin θ * I))‖ ^ 2) := by
              gcongr; exact hcirc r hr
        _ = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r *
            ENNReal.ofReal (‖φ (r * (Real.cos θ + Real.sin θ * I))‖ ^ 2) :=
              (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ = _ := by
          refine lintegral_congr fun θ => ?_
          rw [hpt, indicator_of_mem, smul_eq_mul]
          rw [← hpt (r, θ), mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr.1]
          exact hr.2

/-- A domain of conformal radius `s` has area at least `π s²`. -/
theorem Unif.area {ψ : ℂ → ℂ} {H : Set ℂ} {a : ℂ} (h : Unif ψ H a) :
    ENNReal.ofReal (π * ‖deriv ψ 0‖ ^ 2) ≤ volume H := by
  rw [← h.image, GeneralMultibrot.UnboundedPLYCylinder.volume_image isOpen_ball h.diff h.inj]
  exact pi_mul_sq_le_lintegral (h.diff.deriv isOpen_ball)

lemma Unif.measurable {ψ : ℂ → ℂ} {H : Set ℂ} {a : ℂ} (h : Unif ψ H a) : MeasurableSet H := by
  rw [← h.image]
  exact measurableSet_ball.image_of_continuousOn_injOn h.diff.continuousOn h.inj


end GeneralMultibrot.SatelliteChainArea


-- NOTICE OF MODIFICATION: Revised for Lean 4.37.1 in this Multibrot formalization. See ported/CHANGES.md.
